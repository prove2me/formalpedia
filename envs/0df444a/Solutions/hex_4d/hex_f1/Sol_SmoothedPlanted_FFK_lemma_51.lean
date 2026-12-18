-- Prove2me | solution 1 for SmoothedPlanted.FFK.lemma_51
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:45:32.284007+00:00
-- url     : https://prove2.me/submissions/14783e5e-2233-4791-afd0-2596cd87b21a

import Theorems.hex_89.hex_5b.Thm_CPDNetworks_Unknown_proposition_11
import Definitions.hex_a1.hex_65.Def_SmoothedPlanted_FFK_Reweighted
import Definitions.hex_0c.hex_03.Def_SmoothedPlanted_FFK_Certifiable

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section
open SmoothedPlanted.FFK HighDimProb.RandomMatrices
open scoped Matrix.Norms.L2Operator
namespace LabelBlocks
-- Moment calculations adapted to arbitrary finite ordered sets from garyholm's
-- proof of Lemma 48, Prove2Me submission b7df77ef-8c11-4965-8efc-cca344f551ca.
lemma allows_symm' {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) (i j : V) (a b : Fin q) :
    allows Y i j a b = allows Y j i b a := by
  unfold allows
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h, dif_neg (not_lt.mpr h.le), dif_pos h]
  · simp
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h, dif_pos h]

lemma rho_symm {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) : rho D a b = rho D b a := by
  unfold rho
  congr 3
  ext r; simp [r.2 a b]

lemma key {V : Type} [LinearOrder V] [Fintype V] {q : ℕ} (D : Pair V → PMF (Relation q)) (Pi : Matrix (Fin q) (Fin q) ℝ)
    (hD : Dominates D Pi) (x y : V × Fin q) (hxy : x.1 ≠ y.1) :
    ∃ e : Pair V, ∃ a b : Fin q,
      (∀ Y : CSP V q, adjacency (incompatibilityPrime Y) x y =
        if (Y e).val a b = false then 1 else 0) ∧
      rhoMatrix D x y = rho (D e) a b ∧ Pi x.2 y.2 ≤ rho (D e) a b := by
  classical
  have hA : ∀ Y : CSP V q, adjacency (incompatibilityPrime Y) x y =
      if allows Y x.1 y.1 x.2 y.2 = false then 1 else 0 := by
    intro Y
    unfold adjacency incompatibilityPrime
    have hne : x ≠ y := fun h => hxy (congrArg Prod.fst h)
    have : (SimpleGraph.fromRel (fun x y : V × Fin q =>
        x.1 ≠ y.1 ∧ allows Y x.1 y.1 x.2 y.2 = false)).Adj x y ↔ allows Y x.1 y.1 x.2 y.2 = false := by
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h.2
        · rw [allows_symm']; exact h.2
      · intro h; exact ⟨hne, Or.inl ⟨hxy, h⟩⟩
    by_cases h : allows Y x.1 y.1 x.2 y.2 = false
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨⟨(x.1, y.1), h⟩, x.2, y.2, ?_, ?_, hD _ _ _⟩
    · intro Y; rw [hA]; unfold allows; rw [dif_pos h]
    · unfold rhoMatrix; rw [dif_pos h]
  · refine ⟨⟨(y.1, x.1), h⟩, y.2, x.2, ?_, ?_, ?_⟩
    · intro Y; rw [hA]; unfold allows; rw [dif_neg (not_lt.mpr h.le), dif_pos h]
    · unfold rhoMatrix; rw [dif_neg (not_lt.mpr h.le), dif_pos h]
    · rw [rho_symm]; exact hD _ _ _

lemma rho_nonneg {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) : 0 ≤ rho D a b := ENNReal.toReal_nonneg

lemma rho_le_one {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) : rho D a b ≤ 1 := by
  rw [show rho D a b = D.toMeasure.real {r | r.val a b = false} from by
    unfold rho; rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma pmf_int {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) (u v : ℝ) :
    ∫ r, (if r.val a b = false then u else v) ∂D.toMeasure = u * rho D a b + v * (1 - rho D a b) := by
  classical
  set E : Set (Relation q) := {r | r.val a b = false}
  have hE : MeasurableSet E := trivial
  have hρ : D.toMeasure.real E = rho D a b := by
    unfold rho; rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE]
  have : (fun r : Relation q => if r.val a b = false then u else v) = E.piecewise (fun _ => u) (fun _ => v) := by
    ext r; simp [E, Set.piecewise]
  rw [this, integral_piecewise hE (integrableOn_const) (integrableOn_const),
    setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hE, hρ]
  simp [smul_eq_mul]; ring

lemma transfer {V : Type} [LinearOrder V] [Fintype V] {q : ℕ} (D : Pair V → PMF (Relation q)) (e : Pair V) (F : Relation q → ℝ) :
    ∫ Y, F (Y e) ∂outsideLaw D = ∫ r, F r ∂(D e).toMeasure := by
  have hmp := measurePreserving_eval (fun e => (D e).toMeasure) e
  unfold outsideLaw
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  exact (measurable_from_top (f := F)).aestronglyMeasurable

lemma moments {V : Type} [LinearOrder V] [Fintype V] {q : ℕ} (D : Pair V → PMF (Relation q))
    (Pi : Matrix (Fin q) (Fin q) ℝ)
    (hbox : ∀ a b, 0 ≤ Pi a b ∧ Pi a b ≤ 1) (hD : Dominates D Pi) :
    (∀ x y : V × Fin q, ∫ Y, reweightedQ D Pi Y x y ∂outsideLaw D = 0) ∧
    (∀ (Y : CSP V q) (i j : V) (a b : Fin q), i ≠ j →
      |reweightedQ D Pi Y (i,a) (j,b)| ≤ 1) ∧
    (∀ (i j : V) (a b : Fin q), i ≠ j →
      variance (fun Y => reweightedQ D Pi Y (i,a) (j,b)) (outsideLaw D) ≤ Pi a b) := by
  classical
  have hQ : ∀ (Y : CSP V q) (x y : V × Fin q), reweightedQ D Pi Y x y =
      if x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y then
        Pi x.2 y.2 * (adjacency (incompatibilityPrime Y) x y / rhoMatrix D x y - 1) else 0 := by
    intro Y x y; unfold reweightedQ; rfl
  -- generic integral of Q
  have hint : ∀ x y : V × Fin q, ∫ Y, reweightedQ D Pi Y x y ∂outsideLaw D = 0 := by
    intro x y
    by_cases hc : x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y
    · obtain ⟨e, a, b, hA, hρ, _⟩ := key D Pi hD x y hc.1
      obtain ⟨p, hpp⟩ : ∃ p, Pi x.2 y.2 = p := ⟨_, rfl⟩
      obtain ⟨F, hF⟩ : ∃ F : Relation q → ℝ, F = fun r => if r.val a b = false then p * (1 / rho (D e) a b - 1)
            else p * (0 / rho (D e) a b - 1) := ⟨_, rfl⟩
      have : (fun Y : CSP V q => reweightedQ D Pi Y x y) = fun Y => F (Y e) := by
        ext Y; rw [hQ, if_pos hc, hA, hρ, hpp, hF]; dsimp only; split_ifs <;> rfl
      rw [this, transfer D e F, hF, pmf_int]
      rw [hρ] at hc
      have := hc.2.ne'
      field_simp; ring
    · simp only [hQ, if_neg hc, integral_zero]
  refine ⟨hint, ?_, ?_⟩
  · intro Y i j a b hij
    rw [hQ]
    split_ifs with hc
    · obtain ⟨e, a', b', hA, hρ, hp⟩ := key D Pi hD (i, a) (j, b) hc.1
      rw [hA]
      have hρ' : 0 < rhoMatrix D (i, a) (j, b) := hc.2
      have hr1 : rhoMatrix D (i,a) (j,b) ≤ 1 := hρ ▸ rho_le_one _ _ _
      have hpb := hbox a b
      have hpr : Pi a b ≤ rhoMatrix D (i,a) (j,b) := hρ ▸ hp
      simp only at hpr ⊢
      rw [abs_le]
      split_ifs
      · have e1 : Pi a b * (1 / rhoMatrix D (i, a) (j, b) - 1) = Pi a b / rhoMatrix D (i,a) (j,b) - Pi a b := by
          field_simp
        rw [e1]
        have : Pi a b / rhoMatrix D (i,a) (j,b) ≤ 1 := by rw [div_le_one hρ']; exact hpr
        have : 0 ≤ Pi a b / rhoMatrix D (i,a) (j,b) := div_nonneg hpb.1 hρ'.le
        constructor <;> linarith
      · simp; constructor <;> linarith
    · simp
  · intro i j a b hij
    set x : V × Fin q := (i, a); set y : V × Fin q := (j, b)
    by_cases hc : x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y
    · obtain ⟨e, a', b', hA, hρ, hp⟩ := key D Pi hD x y hc.1
      have hρ' : 0 < rho (D e) a' b' := hρ ▸ hc.2
      have hr1 := rho_le_one (D e) a' b'
      set ρ := rho (D e) a' b'
      have hpb := hbox a b
      have hpr : Pi a b ≤ ρ := hp
      obtain ⟨p, hpp⟩ : ∃ p, Pi a b = p := ⟨_, rfl⟩
      rw [hpp] at hpb hpr ⊢
      obtain ⟨F, hF⟩ : ∃ F : Relation q → ℝ, F = fun r => if r.val a' b' = false then p * (1 / ρ - 1)
            else p * (0 / ρ - 1) := ⟨_, rfl⟩
      have hfun : (fun Y : CSP V q => reweightedQ D Pi Y x y) = fun Y => F (Y e) := by
        ext Y; rw [hQ, if_pos hc, hA, hρ, show x.2 = a from rfl, show y.2 = b from rfl, hpp, hF]
        dsimp only; split_ifs <;> rfl
      have hmeas : AEMeasurable (fun Y => reweightedQ D Pi Y x y) (outsideLaw D) := by
        rw [hfun]
        exact ((measurable_of_countable F).comp (measurable_pi_apply e)).aemeasurable
      rw [variance_eq_integral hmeas, hint x y]
      have hfun' : ∀ Y, reweightedQ D Pi Y x y = F (Y e) := fun Y => congrFun hfun Y
      simp only [hfun']
      obtain ⟨G, hG⟩ : ∃ G : Relation q → ℝ, G = fun r => if r.val a' b' = false then (p * (1 / ρ - 1)) ^ 2
            else (p * (0 / ρ - 1)) ^ 2 := ⟨_, rfl⟩
      have : (fun Y : CSP V q => (F (Y e) - 0) ^ 2) = fun Y => G (Y e) := by
        ext Y; rw [hF, hG]; dsimp only; split_ifs <;> simp
      rw [this, transfer D e G, hG, pmf_int, show rho (D e) a' b' = ρ from rfl]
      set t := p / ρ with ht
      have hpt : p = t * ρ := by rw [ht]; field_simp
      have t1 : t ≤ 1 := by rw [ht, div_le_one hρ']; exact hpr
      have t0 : 0 ≤ t := div_nonneg hpb.1 hρ'.le
      rw [hpt]
      have e1 : t * ρ * (1 / ρ - 1) = t * (1 - ρ) := by field_simp
      rw [e1]
      simp only [zero_div, zero_sub, mul_neg, mul_one, neg_sq]
      have h1 : 0 ≤ 1 - ρ := by linarith
      nlinarith [mul_nonneg t0 h1, mul_nonneg (mul_nonneg t0 h1) hρ'.le, mul_nonneg t0 hρ'.le]
    · have : (fun Y : CSP V q => reweightedQ D Pi Y x y) = fun _ => 0 := by
        ext Y; rw [hQ, if_neg hc]
      rw [this, show (fun _ : CSP V q => (0:ℝ)) = (0 : CSP V q → ℝ) from rfl,
        ProbabilityTheory.variance_zero]
      exact (hbox a b).1


variable {V : Type} [LinearOrder V] [Fintype V] {m q : ℕ}
variable (D : Pair V → PMF (Relation q)) (P : Matrix (Fin q) (Fin q) ℝ)
  (e : Fin m ≃o V) (a b : Fin q)

def W (i j : Fin m) (Y : CSP V q) := reweightedQ D P Y (e i,a) (e j,b)

def evalEdge (p : Pair V) (r : Relation q) : ℝ :=
  if 0 < rho (D p) a b then P a b *
    ((if r.val a b = false then 1 else 0) / rho (D p) a b - 1) else 0

omit [Fintype V] in
lemma sides {i j : Fin m} (h : i < j) (Y : CSP V q) :
    let p : Pair V := ⟨(e i,e j),e.strictMono h⟩
    W D P e a b i j Y = evalEdge D P a b p (Y p) ∧
    W D P e a b j i Y = evalEdge D P a b p (Y p) := by
  classical
  have lt := e.strictMono h
  have adj (x y : V) (hn : x ≠ y) :
      adjacency (incompatibilityPrime Y) (x,a) (y,b) =
      if allows Y x y a b = false then 1 else 0 := by
    have ne : (x,a) ≠ (y,b) := fun h => hn (congrArg Prod.fst h)
    simp [adjacency,incompatibilityPrime,SimpleGraph.fromRel_adj,hn,Ne.symm hn,allows_symm' Y y x b a]
  let p : Pair V := ⟨(e i,e j),lt⟩
  have sy := (Y p).property b a
  have sy' := rho_symm (D p) b a
  dsimp only [p] at sy sy'
  simp only [W,reweightedQ,adj _ _ lt.ne,adj _ _ lt.ne',rhoMatrix,allows,dif_pos lt,
    dif_neg (not_lt.mpr lt.le),ne_eq,lt.ne,lt.ne',not_false_eq_true,true_and,evalEdge,sy,sy']

omit [Fintype V] in
lemma diag (i : Fin m) : W D P e a b i i = fun _ => 0 := by
  funext Y
  simp [W,reweightedQ]

abbrev Up (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}

lemma indep : iIndepFun (fun p : Up m => W D P e a b p.val.1 p.val.2) (outsideLaw D) := by
  classical
  have : IsProbabilityMeasure (outsideLaw D) := by unfold outsideLaw; infer_instance
  have hi : iIndepFun (fun p Y => evalEdge D P a b p (Y p)) (outsideLaw D) :=
    iIndepFun_pi (μ := fun p => (D p).toMeasure) (X := evalEdge D P a b)
      (fun p => (measurable_of_countable _).aemeasurable)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases h : ∀ p ∈ s, p.val.1 < p.val.2
  · let g : ↥s → Pair V := fun p => ⟨(e p.val.val.1,e p.val.val.2),e.strictMono (h _ p.property)⟩
    have hg : Function.Injective g := by
      intro p r he
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (e.injective (congrArg (fun t : Pair V => t.val.1) he))
        (e.injective (congrArg (fun t : Pair V => t.val.2) he))
    have w : iIndepFun (fun p : ↥s => W D P e a b p.val.val.1 p.val.val.2) (outsideLaw D) := by
      convert hi.precomp hg using 1
      funext p Y
      exact (sides D P e a b (h _ p.property) Y).1
    have z := w.measure_inter_preimage_eq_mul s.attach (sets := fun p => sets p.val)
      (fun p _ => hs _ p.property)
    rw [← Finset.prod_attach]
    convert z using 2
    ext Y
    simp
  push Not at h
  obtain ⟨p,hp,hge⟩ := h
  have he : W D P e a b p.val.1 p.val.2 = fun _ => 0 := by rw [le_antisymm p.property hge,diag]
  have hr := ih (s.erase p) (Finset.erase_ssubset hp) (fun i hi => hs i (Finset.mem_of_mem_erase hi))
  rw [← Finset.insert_erase hp,Finset.set_biInter_insert,Finset.prod_insert (Finset.notMem_erase _ _),he]
  by_cases hz : 0 ∈ sets p <;> simp [hz,hr,-Finset.mem_erase]

open Matrix
section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def col (f : I → J) : Matrix J I ℝ := Matrix.of fun j i => if j = f i then 1 else 0

lemma contraction (f : I → J) (hf : Function.Injective f) : ‖col f‖ ≤ 1 := by
  have he : (col f)ᴴ * col f = 1 := by
    ext i j
    simp [col,Matrix.mul_apply,Matrix.one_apply,hf.eq_iff,eq_comm]
  have hn := l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℝ)
  rw [conjTranspose_one,one_mul] at hn
  have h := l2_opNorm_conjTranspose_mul_self (col f)
  rw [he] at h
  have h1 : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by nlinarith
  nlinarith

lemma sandwich (A : Matrix I I ℝ) (B C : Matrix J I ℝ) (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1) :
    ‖B * A * Cᴴ‖ ≤ ‖A‖ := by
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb))

lemma entry (A : Matrix I I ℝ) (i j : I) : A i j ≤ ‖A‖ := by
  let f := fun (k : I) (_ : Unit) => k
  have h (k : I) : ‖(col (f k))ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact contraction _ (fun _ _ _ => Subsingleton.elim _ _)
  have he : (col (f i))ᴴ * A * ((col (f j))ᴴ)ᴴ = diagonal (fun _ : Unit => A i j) := by
    ext ⟨⟩ ⟨⟩
    simp [col,f,mul_apply]
  have hn := sandwich A _ _ (h i) (h j)
  rw [he,l2_opNorm_diagonal] at hn
  exact (le_abs_self _).trans ((norm_le_pi_norm (fun _ : Unit => A i j) () |>.trans hn) |>.trans' (by simp))
end

def embed (e : Fin m ≃o V) (a : Fin q) := col fun i => (e i,a)

lemma combine (Y : CSP V q) {r : ℝ}
    (h : ∀ a b, ‖Matrix.of (fun i j => W D P e a b i j Y)‖ ≤ r) :
    spectralNorm (reweightedQ D P Y) ≤ q * (q * r) := by
  have eq : reweightedQ D P Y =
      ∑ a, ∑ b, embed e a * Matrix.of (fun i j => W D P e a b i j Y) * (embed e b)ᴴ := by
    ext ⟨i,a⟩ ⟨j,b⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp [Matrix.sum_apply,embed,col,mul_apply,W,Prod.mk.injEq,ite_and,ite_mul,mul_ite]
  have hc (a : Fin q) : ‖embed e a‖ ≤ 1 :=
    contraction _ (fun _ _ h => e.injective (congrArg Prod.fst h))
  rw [SmoothedPlanted.FFK.spectralNorm,eq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin q, ∑ _b : Fin q, r := by
      refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun b _ => (sandwich _ _ _ (hc a) (hc b)).trans (h a b)
    _ = _ := by simp

lemma min_le : piMin P ≤ spectralNorm P := by
  unfold piMin
  by_cases h : ∃ a b, 0 < P a b
  · obtain ⟨i,j,hij⟩ := h
    apply le_trans _ (entry P i j)
    apply csInf_le _ (show P i j ∈ {z | ∃ a b, z = P a b ∧ 0 < P a b} from ⟨i,j,rfl,hij⟩)
    exact ⟨0,by rintro _ ⟨a,b,rfl,h⟩; exact h.le⟩
  push Not at h
  rw [show {z | ∃ a b, z = P a b ∧ 0 < P a b} = ∅ by ext; simp [not_lt.mpr (h _ _)],
    Real.sInf_empty]
  exact norm_nonneg _

lemma decay {n : ℕ} {c x : ℝ} (hn : 0 < (n:ℝ)) (hc : 0 < c)
    (hx : 3*c*Real.log n ≤ x^2) (hm : m ≤ n) :
    m * Real.exp (-x ^ 2 / (c * 1 ^ 2)) ≤ ((n:ℝ)^2)⁻¹ := by
  have he : -x ^ 2 / (c * 1 ^ 2) ≤ -((3:ℕ) * Real.log (n:ℝ)) := by
    rw [one_pow,mul_one,div_le_iff₀ hc]
    push_cast
    linarith
  apply (mul_le_mul (show (m:ℝ) ≤ n by exact_mod_cast hm) (Real.exp_le_exp.mpr he)
    (Real.exp_pos _).le hn.le).trans
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hn]
  exact le_of_eq (by field_simp)

lemma varBound (hbox : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) (hd : Dominates D P)
    (i : Fin m) {n : ℕ} (hm : m ≤ n) :
    Real.sqrt (∑ j, variance (W D P e a b i j) (outsideLaw D)) ≤
      Real.sqrt ((n:ℝ) * spectralNorm P) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin m, spectralNorm P := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        rw [diag,show (fun _ : CSP V q => (0:ℝ)) = (0 : CSP V q → ℝ) from rfl,variance_zero]
        exact norm_nonneg _
      exact ((moments D P hbox hd).2.2 (e i) (e j) a b (e.injective.ne h)).trans (entry P a b)
    _ = m * spectralNorm P := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (norm_nonneg _)

end LabelBlocks
open LabelBlocks
theorem solution : ∀ q : ℕ, 1 ≤ q → ∃ C0 C1 c : ℝ, ∃ N0 : ℕ,
    0 < C0 ∧ 0 < C1 ∧ 0 < c ∧ 2 ≤ N0 ∧
    ∀ (n : ℕ) (S : Finset (Fin n)) (Pi : Matrix (Fin q) (Fin q) ℝ)
      (D : Pair (↑Sᶜ) → PMF (Relation q)),
      N0 ≤ n → (∀ a b, 0 ≤ Pi a b ∧ Pi a b ≤ 1) →
      C0 * Real.log n / n ≤ piMin Pi → Dominates D Pi →
      1 - (n : ℝ) ^ (-c) ≤
        ((outsideLaw D) {Y | spectralNorm (reweightedQ D Pi Y) ≤
          C1 * Real.sqrt ((n : ℝ) * spectralNorm Pi)}).toReal := by
  intro q hq
  obtain ⟨c,hc,tail⟩ := CPDNetworks.Unknown.proposition_11 (1/2) (by norm_num) le_rfl
  let L := 2 * Real.sqrt 2 * (1 + 1/2)
  have hL : 0 < L := by unfold L; positivity
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  refine ⟨3*c,(q:ℝ)*q*(L+1),1,max 2 (q*q),by positivity,by positivity,one_pos,
    le_max_left _ _,?_⟩
  intro n S P D hn hbox hmin hd
  have hnn : 2 ≤ n := (le_max_left _ _).trans hn
  have hn' : 0 < (n:ℝ) := by positivity
  let V := ↥(Sᶜ)
  let m := Fintype.card V
  let e : Fin m ≃o V := monoEquivOfFin V rfl
  have hm : m ≤ n := by
    simpa [m,V] using Finset.card_le_univ (Sᶜ)
  let x := Real.sqrt ((n:ℝ) * spectralNorm P)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : 3*c*Real.log n ≤ x^2 := by
    rw [Real.sq_sqrt (mul_nonneg hn'.le (show 0 ≤ spectralNorm P from norm_nonneg _)),mul_comm (n:ℝ)]
    exact (div_le_iff₀ hn').mp (hmin.trans (LabelBlocks.min_le P))
  have : IsProbabilityMeasure (outsideLaw D) := by unfold outsideLaw; infer_instance
  let bad := fun p : Fin q × Fin q =>
    {Y : CSP V q | (L+1)*x < ‖Matrix.of (fun i j => W D P e p.1 p.2 i j Y)‖}
  have hb (p : Fin q × Fin q) : (outsideLaw D).real (bad p) ≤ ((n:ℝ)^2)⁻¹ := by
    rcases p with ⟨a,b⟩
    by_cases hm0 : 1 ≤ m
    swap
    · have hem : IsEmpty (Fin m) := by rw [show m = 0 by omega]; infer_instance
      have he : bad (a,b) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro Y
        have he : Matrix.of (fun i j => W D P e a b i j Y) = 0 := Subsingleton.elim _ _
        simp only [bad,Set.mem_ofPred_eq,he,norm_zero,not_lt]
        positivity
      rw [he,measureReal_empty]
      positivity
    have : Nonempty (Fin m) := ⟨⟨0,hm0⟩⟩
    have sym (i j : Fin m) (Y : CSP V q) : W D P e a b i j Y = W D P e a b j i Y := by
      rcases lt_trichotomy i j with h|rfl|h
      · exact (sides D P e a b h Y).1.trans (sides D P e a b h Y).2.symm
      · rfl
      exact (sides D P e a b h Y).2.trans (sides D P e a b h Y).1.symm
    obtain ⟨hmean,habs,_⟩ := moments D P hbox hd
    have absW (i j : Fin m) : ∀ᵐ Y ∂outsideLaw D, |W D P e a b i j Y| ≤ 1 := by
      apply Filter.Eventually.of_forall
      intro Y
      by_cases h : i = j
      · subst j; simp [diag]
      exact habs Y _ _ a b (e.injective.ne h)
    have ht := tail m (outsideLaw D) (W D P e a b) 1 hm0
      (fun i j => measurable_of_countable _) sym (indep D P e a b)
      (fun i j => hmean _ _) one_pos absW x hx
    apply le_trans _ (ht.trans (decay hn' hc hx2 hm))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro Y hy
    have hv : (⨆ i, Real.sqrt (∑ j, variance (W D P e a b i j) (outsideLaw D))) ≤ x :=
      ciSup_le (fun i => varBound D P e a b hbox hd i hm)
    change (L+1)*x < ‖Matrix.of (fun i j => W D P e a b i j Y)‖ at hy
    change L * (⨆ i, Real.sqrt (∑ j, variance (W D P e a b i j) (outsideLaw D))) + x ≤ ‖Matrix.of (fun i j => W D P e a b i j Y)‖
    apply le_trans _ (le_of_lt hy)
    rw [add_mul,one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hv hL.le) _
  let B := ⋃ p, bad p
  have hb' : (outsideLaw D).real B ≤ (n:ℝ)⁻¹ := by
    apply (measureReal_iUnion_fintype_le bad).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hb p)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul]
    have hqn : (q:ℝ)*q ≤ n := by exact_mod_cast (show q*q ≤ n from (le_max_right _ _).trans hn)
    exact (mul_le_mul_of_nonneg_right hqn (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹)).trans
      (le_of_eq (by field_simp))
  rw [Real.rpow_neg_one]
  apply le_trans (b := (outsideLaw D).real Bᶜ)
  · rw [probReal_compl_eq_one_sub (Set.to_countable B).measurableSet]
    exact sub_le_sub_left hb' _
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro Y hy
  have h (a b : Fin q) : ‖Matrix.of (fun i j => W D P e a b i j Y)‖ ≤ (L+1)*x :=
    le_of_not_gt fun h => hy (Set.mem_iUnion.mpr ⟨(a,b),h⟩)
  apply (combine D P e Y h).trans
  exact le_of_eq (by dsimp [x]; ring)

end
