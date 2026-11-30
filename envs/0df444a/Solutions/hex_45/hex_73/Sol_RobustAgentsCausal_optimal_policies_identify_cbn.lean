-- Prove2me | solution 1 for RobustAgentsCausal.optimal_policies_identify_cbn
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:56:01.610671+00:00
-- url     : https://prove2.me/submissions/fcc724f4-cf0a-4a58-bef0-22986efeb6ef

import Mathlib
import Definitions.hex_bf.hex_9f.Def_RobustAgentsCausal_Basic

open MeasureTheory

namespace RobustAgentsCausal

theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 2 ≤ k i) {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (paD paU : Finset ι) :
    ∃ F : UParam k A paU → Oracle k A →
        Set ι × (ι → Finset ι) × ((i : ι) → Cfg k → Fin (k i) → ℝ),
      ∀ pa : ι → Finset ι, IsAcyclic pa →
        ∀ᵐ θ : CPDParam k pa × UParam k A paU, ValidParam pa θ.1 →
          DomainDependent pa paD (utilOf paU θ.2) →
          ∀ O : Oracle k A, IsOptimalOracle paD (cpdOf pa θ.1) (utilOf paU θ.2) O →
            (F θ.2 O).1 = ancU pa paD paU ∧
            ∀ i ∈ ancU pa paD paU, (F θ.2 O).2.1 i = pa i ∧ (F θ.2 O).2.2 i = cpdOf pa θ.1 i := by
  classical
  have contextOptimal (S : Finset ι) (μ : Cfg k → ℝ) (u : A → Cfg k → ℝ)
      (π : Cfg k → A → ℝ) (hp : IsOptimal S μ u π) (c : Cfg k) (a : A) :
      ctxUtil μ u S c a ≤ ∑ d, π c d * ctxUtil μ u S c d := by
    let B := Finset.univ.filter (fun x : Cfg k => AgreeOn S c x)
    let ρ := fun x d => if x ∈ B then (if d = a then (1:ℝ) else 0) else π x d
    have member (x : Cfg k) : x ∈ B ↔ AgreeOn S c x := by simp [B]
    have pol : IsPolicy S ρ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x d; dsimp [ρ]; split_ifs <;> first | positivity | exact hp.1.1 _ _
      · intro x; by_cases hx : x ∈ B <;> simp [ρ,hx,hp.1.2.1]
      · intro x y hxy
        have eq : x ∈ B ↔ y ∈ B := by
          rw [member,member]
          exact ⟨fun h i hi => (h i hi).trans (hxy i hi),
            fun h i hi => (h i hi).trans (hxy i hi).symm⟩
        by_cases hx : x ∈ B
        · simp [ρ,hx,eq.mp hx]
        · have hy : y ∉ B := fun hy => hx (eq.mpr hy)
          simpa [ρ,hx,hy] using hp.1.2.2 x y hxy
    have hm := hp.2 ρ pol
    have decomp : expUtil μ u ρ - expUtil μ u π =
        ctxUtil μ u S c a - ∑ d, π c d * ctxUtil μ u S c d := by
      unfold expUtil ctxUtil
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := B), ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ B
      · have he := hp.1.2.2 c x (member x |>.mp hx)
        simp [ρ,hx,member x |>.mp hx,he,mul_left_comm]
      · have hx' : ¬ AgreeOn S c x := fun h => hx ((member x).mpr h)
        simp [ρ,hx,hx']
    linarith
  have support (S : Finset ι) (μ : Cfg k → ℝ) (u : A → Cfg k → ℝ)
      (π : Cfg k → A → ℝ) (hp : IsOptimal S μ u π) (c : Cfg k) (d : A) (hd : 0 < π c d) :
      ∀ e, ctxUtil μ u S c e ≤ ctxUtil μ u S c d := by
    let V := ctxUtil μ u S c
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
    have hmax (e : A) := ha e (Finset.mem_univ e)
    intro e
    change V e ≤ V d
    by_contra! h
    have pos : 0 < ∑ b, π c b * (V a - V b) := Finset.sum_pos'
      (fun b _ => mul_nonneg (hp.1.1 _ _) (sub_nonneg.mpr (hmax b)))
      ⟨d,Finset.mem_univ d,mul_pos hd (sub_pos.mpr (h.trans_le (hmax e)))⟩
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.1.2.1,one_mul] at pos
    exact (not_lt_of_ge (contextOptimal S μ u π hp c a)) (sub_pos.mp pos)
  have hard (P : (i : ι) → Cfg k → Fin (k i) → ℝ) (norm : ∀ i c, ∑ v, P i c v = 1)
      (x c : Cfg k) : localJoint P (fun i _ => x i) c = if c = x then 1 else 0 := by
    classical
    unfold localJoint
    by_cases h : c = x
    · subst c
      simp [localCPD,norm]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ : ∃ i, c i ≠ x i := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [localCPD,Ne.symm hj]
  have affine (P : (i : ι) → Cfg k → Fin (k i) → ℝ) (w z : LocalInt k → ℝ)
      (u : A → Cfg k → ℝ) (S : Finset ι) (c : Cfg k) (d : A) (q : ℝ) :
      ctxUtil (mixJoint P (fun f => q*w f + (1-q)*z f)) u S c d =
      q*ctxUtil (mixJoint P w) u S c d + (1-q)*ctxUtil (mixJoint P z) u S c d := by
    have mix (x : Cfg k) : mixJoint P (fun f => q*w f + (1-q)*z f) x =
        q*mixJoint P w x + (1-q)*mixJoint P z x := by
      simp [mixJoint, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [ctxUtil,mix,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  have crossing (q b t : ℝ) (hq : 0 < q) (h : q*t + (1-q)*b = 0) :
      t = -((1-q)*b)/q := by
    apply (eq_div_iff hq.ne').2
    linarith [mul_comm q t]
  have commonQuery (u₀ : UParam k A paU) (O : Oracle k A) (pa : ι → Finset ι)
      (p₀ : CPDParam k pa) (hd : DomainDependent pa paD (utilOf paU u₀))
      (ho : IsOptimalOracle paD (cpdOf pa p₀) (utilOf paU u₀) O)
      (S : Finset ι) (hS : S ⊆ paD) (hs : Disjoint S paU) (c : Cfg k)
      (w : LocalInt k → ℝ) (hw : IsMixture w) :
      ∃ r : A × A × ℝ, r.1 ≠ r.2.1 ∧ ∀ (p : ι → Finset ι) (par : CPDParam k p),
        IsOptimalOracle paD (cpdOf p par) (utilOf paU u₀) O →
        r.2.2 = ctxUtil (mixJoint (cpdOf p par) w) (utilOf paU u₀) S c r.1 -
          ctxUtil (mixJoint (cpdOf p par) w) (utilOf paU u₀) S c r.2.1 := by
    let u := utilOf paU u₀
    have supported {π : Cfg k → A → ℝ} (hπ : IsPolicy S π) : ∃ b, 0 < π c b := by
      by_contra! hh
      have := Finset.sum_nonpos (s := Finset.univ) (fun b _ => hh b)
      linarith [hπ.2.1 c]
    obtain ⟨b,hb⟩ := supported (ho S hS w hw).1
    have defeats : ∃ y e, u b y < u e y := by
      by_contra! best
      obtain ⟨P,P',hP,hP',hh⟩ := hd
      let π := fun (_ : Cfg k) (a : A) => if a = b then (1 : ℝ) else 0
      have opt (Q) (hQ : IsCPD pa Q) : IsOptimal paD (jointProb Q) u π := by
        refine ⟨⟨fun _ _ => by dsimp [π]; split <;> norm_num, fun _ => by simp [π],
          fun _ _ _ => rfl⟩, ?_⟩
        intro ρ hρ
        rw [add_zero]
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => (hQ i).1 _ _)
        calc
          _ ≤ ∑ a, ρ y a * u b y := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (best y a) (hρ.1 y a)
          _ = _ := by simp [π, ← Finset.sum_mul, hρ.2.1]
      exact hh π (opt P hP) (opt P' hP')
    obtain ⟨y,e,he⟩ := defeats
    let x : Cfg k := fun i => if i ∈ S then c i else y i
    have hx : AgreeOn S c x := fun i hi => by simp [x,hi]
    have ux (a : A) : u a x = u a y := by
      apply congrArg (u₀ a)
      funext j
      simp [x,Finset.disjoint_right.mp hs j.property]
    let z := fun f : LocalInt k => if f = (fun i _ => x i) then (1:ℝ) else 0
    have hz : IsMixture z := ⟨fun f => by dsimp [z]; split <;> norm_num, by simp [z]⟩
    have below (j n : ℕ) (h : j+1 < n) : j < n-1 := by omega
    have row (n : ℕ) (hn : 0 < n) (g : Fin (n-1) → ℝ) :
        (∑ v : Fin n, if h : v.val + 1 < n then g ⟨v.val, below _ _ h⟩ else 1 - ∑ j, g j) = 1 := by
      cases n with
      | zero => omega
      | succ n =>
        rw [Fin.sum_univ_castSucc]
        simp
    let Model := (p : ι → Finset ι) × CPDParam k p
    let P := fun m : Model => cpdOf m.1 m.2
    let T := fun m : Model => ctxUtil (mixJoint (P m) w) u S c
    have hardScore (m : Model) (a : A) : ctxUtil (mixJoint (P m) z) u S c a = u a x := by
      have norm (i : ι) (v : Cfg k) : ∑ j, P m i v j = 1 := row (k i) (by have := hk i; omega) _
      simp [ctxUtil,mixJoint,z,hard _ norm,hx]
    let valid := fun m : Model => IsOptimalOracle paD (P m) u O
    let G := fun (m : Model) (q : ℝ) (a : A) => q * T m a + (1-q)*u a x
    let K := fun a : A => {q : ℝ | ∀ m, valid m → ∀ d, G m q d ≤ G m q a}
    have closed (a : A) : IsClosed (K a) := by
      dsimp only [K]
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun d =>
        isClosed_le (by dsimp [G]; fun_prop) (by dsimp [G]; fun_prop)
    have cover (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : ∃ a, q ∈ K a := by
      let v := fun f => q*w f + (1-q)*z f
      have hm : IsMixture v := by
        refine ⟨fun f => add_nonneg (mul_nonneg hq.1 (hw.1 f))
          (mul_nonneg (sub_nonneg.mpr hq.2) (hz.1 f)), ?_⟩
        simp [v,Finset.sum_add_distrib,← Finset.mul_sum,hw.2,hz.2]
      obtain ⟨a,ha'⟩ := supported (ho S hS v hm).1
      refine ⟨a, fun m hm' d => ?_⟩
      simpa only [G,T,v,affine,hardScore] using
        support S _ u _ (hm' S hS v hm) c a ha' d
    have one : (1:ℝ) ∈ K b := by
      intro m hm d
      simpa [G,T] using support S _ u _ (hm S hS w hw) c b hb d
    have zero : (0:ℝ) ∉ K b := by
      intro h
      have h' := h (⟨pa,p₀⟩ : Model) ho e
      simp [G,ux] at h'
      linarith
    let V := ⋃ j : {a : A // a ≠ b}, K j.val
    have cc : Set.Icc (0:ℝ) 1 ⊆ K b ∪ V := by
      intro q hq
      obtain ⟨a,ha'⟩ := cover q hq
      by_cases h : a = b
      · exact Or.inl (h ▸ ha')
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨a,h⟩,ha'⟩)
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    obtain ⟨q,hq,hbq,hvq⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Icc (a := (0:ℝ)) (b := 1)) _ _ (closed b)
      (isClosed_iUnion_of_finite fun j : {a : A // a ≠ b} => closed j.val) cc
      ⟨1,⟨zero_le_one,le_rfl⟩,one⟩ ⟨0,h0,(cc h0).resolve_left zero⟩
    obtain ⟨⟨a,hab⟩,haq⟩ := Set.mem_iUnion.mp hvq
    have hpos : 0 < q := lt_of_le_of_ne hq.1 (fun h => zero (h.symm ▸ hbq))
    refine ⟨(a,b,-((1-q)*(u a x - u b x))/q), hab, ?_⟩
    intro p par hor
    let m : Model := ⟨p,par⟩
    have eq := le_antisymm (hbq m hor a) (haq m hor b)
    change -((1-q)*(u a x - u b x))/q = T m a - T m b
    apply Eq.symm
    apply crossing _ _ _ hpos
    dsimp only [G] at eq
    linarith only [eq]
  let J := {j : A × A // j.1 ≠ j.2}
  have fixedContrast (L : J → (LocalInt k → ℝ) →ₗ[ℝ] ℝ)
      (cover : ∀ w, IsMixture w → ∃ j, L j w = 0) : ∃ j, L j = 0 := by
    by_contra! hn
    have avoid (j : J) : ∀ᵐ w ∂volume, w ∉ LinearMap.ker (L j) := by
      rw [ae_iff]
      convert Measure.addHaar_submodule volume (LinearMap.ker (L j))
        (fun h => hn j (LinearMap.ker_eq_top.mp h)) using 2
      ext z
      simp
    have allAvoid : ∀ᵐ w ∂volume, ∀ j, w ∉ LinearMap.ker (L j) := ae_all_iff.mpr avoid
    let B := {w : LocalInt k → ℝ | ∀ i, 0 < w i}
    have op : IsOpen B := by
      dsimp only [B]
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have pos := op.measure_pos volume (show B.Nonempty from ⟨fun _ => 1,fun _ => zero_lt_one⟩)
    obtain ⟨w,hw,hnz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
      (ae_restrict_of_ae allAvoid)
    let t := ∑ i, w i
    have ht : 0 < t := Finset.sum_pos (fun i _ => hw i) ⟨fun _ => id,Finset.mem_univ _⟩
    have hm : IsMixture (t⁻¹ • w) := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr ht.le) (hw i).le, ?_⟩
      change ∑ i, t⁻¹ * w i = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ ht.ne'
    obtain ⟨j,hj⟩ := cover _ hm
    rw [map_smul, smul_eq_mul] at hj
    exact hnz j ((mul_eq_zero.mp hj).resolve_left (inv_ne_zero ht.ne'))
  have sharedContrast (u₀ : UParam k A paU) (O : Oracle k A)
      (pa pb : ι → Finset ι) (p : CPDParam k pa) (q : CPDParam k pb)
      (hd : DomainDependent pa paD (utilOf paU u₀))
      (hp : IsOptimalOracle paD (cpdOf pa p) (utilOf paU u₀) O)
      (hq : IsOptimalOracle paD (cpdOf pb q) (utilOf paU u₀) O)
      (S : Finset ι) (hs : S ⊆ paD) (hdis : Disjoint S paU) (c : Cfg k) :
      ∃ a b : A, a ≠ b ∧ ∀ f : LocalInt k,
        ctxUtil (localJoint (cpdOf pa p) f) (utilOf paU u₀) S c a -
          ctxUtil (localJoint (cpdOf pa p) f) (utilOf paU u₀) S c b =
        ctxUtil (localJoint (cpdOf pb q) f) (utilOf paU u₀) S c a -
          ctxUtil (localJoint (cpdOf pb q) f) (utilOf paU u₀) S c b := by
    let score := fun (P : (i : ι) → Cfg k → Fin (k i) → ℝ) (a : A) =>
      ( { toFun := fun w => ctxUtil (mixJoint P w) (utilOf paU u₀) S c a
          map_add' := by
            intro x y
            simp [ctxUtil,mixJoint,add_mul,Finset.sum_add_distrib]
          map_smul' := by
            intro r x
            simp [ctxUtil,mixJoint,mul_assoc,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.mul_sum, mul_assoc] } : (LocalInt k → ℝ) →ₗ[ℝ] ℝ)
    let Pair := {j : A × A // j.1 ≠ j.2}
    let L := fun j : Pair => (score (cpdOf pa p) j.1.1 - score (cpdOf pa p) j.1.2) -
      (score (cpdOf pb q) j.1.1 - score (cpdOf pb q) j.1.2)
    obtain ⟨j,hj⟩ := fixedContrast L (by
      intro w hw
      obtain ⟨r,hr,eq⟩ := commonQuery u₀ O pa p hd hp S hs hdis c w hw
      exact ⟨⟨(r.1,r.2.1),hr⟩,sub_eq_zero.mpr ((eq pa p hp).symm.trans (eq pb q hq))⟩)
    refine ⟨j.1.1,j.1.2,j.2,fun f => ?_⟩
    have e := LinearMap.congr_fun hj (fun g => if g = f then 1 else 0)
    simpa [L,score,mixJoint,ctxUtil,sub_eq_zero] using e
  have gateJoint (P : (i : ι) → Cfg k → Fin (k i) → ℝ)
      (norm : ∀ i c, ∑ v, P i c v = 1) (f : LocalInt k) (i : ι)
      (v a b : Fin (k i)) (c : Cfg k) :
      localJoint P (Function.update f i (fun t => if t = v then a else b)) c -
        localJoint P (Function.update f i (fun _ => b)) c =
      P i c v * (localJoint P (Function.update f i (fun _ => a)) c -
        localJoint P (Function.update f i (fun _ => b)) c) := by
    let rest := ∏ j ∈ Finset.univ.erase i, localCPD P f j c (c j)
    have factor (g : Fin (k i) → Fin (k i)) :
        localJoint P (Function.update f i g) c =
          rest * ∑ t ∈ Finset.univ.filter (fun t => g t = c i), P i c t := by
      unfold localJoint
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        simp only [localCPD,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · simp [localCPD]
    simp only [factor,Finset.sum_filter]
    have gate (t : Fin (k i)) :
        (if (if t = v then a else b) = c i then P i c t else 0) =
          (if b = c i then P i c t else 0) +
            (if t = v then (if a = c i then P i c t else 0) -
              (if b = c i then P i c t else 0) else 0) := by
      by_cases h : t = v <;> simp [h]
    simp_rw [gate]
    rw [Finset.sum_add_distrib]
    by_cases ha : a = c i <;> by_cases hb : b = c i <;> simp [ha,hb,norm] <;> ring
  have readGate (P Q : (i : ι) → Cfg k → Fin (k i) → ℝ)
      (nP : ∀ i c, ∑ v, P i c v = 1) (nQ : ∀ i c, ∑ v, Q i c v = 1)
      (H : Cfg k → ℝ) (f : LocalInt k) (i : ι) (v a b : Fin (k i)) (x : Cfg k)
      (same : ∀ g, ∑ c, localJoint P g c * H c = ∑ c, localJoint Q g c * H c)
      (rows : ∀ (R : (j : ι) → Cfg k → Fin (k j) → ℝ), R = P ∨ R = Q →
        ∀ c, localJoint R (Function.update f i (fun _ => a)) c ≠
          localJoint R (Function.update f i (fun _ => b)) c → R i c v = R i x v)
      (signal : ∑ c, localJoint P (Function.update f i (fun _ => a)) c * H c ≠
        ∑ c, localJoint P (Function.update f i (fun _ => b)) c * H c) : P i x v = Q i x v := by
    let E := fun (R : (j : ι) → Cfg k → Fin (k j) → ℝ) (g : Fin (k i) → Fin (k i)) =>
      ∑ c, localJoint R (Function.update f i g) c * H c
    let gate := fun t => if t = v then a else b
    let hi := fun (_ : Fin (k i)) => a
    let lo := fun (_ : Fin (k i)) => b
    have calcE (R : (j : ι) → Cfg k → Fin (k j) → ℝ)
        (hR : R = P ∨ R = Q) (nr : ∀ j c, ∑ t, R j c t = 1) :
        E R gate - E R lo = R i x v * (E R hi - E R lo) := by
      simp only [E,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [← sub_mul,gate,hi,lo,gateJoint R nr f i v a b c]
      by_cases eq : localJoint R (Function.update f i (fun _ => a)) c =
          localJoint R (Function.update f i (fun _ => b)) c
      · simp [eq]
      · rw [rows R hR c eq,mul_assoc]
    have z := calcE Q (Or.inr rfl) nQ
    have eqE (g) : E P g = E Q g := same _
    simp only [← eqE] at z
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show E P hi ≠ E P lo from signal))
    exact (calcE P (Or.inl rfl) nP).symm.trans z
  let Desc := fun (g h : ι → Finset ι) (i j : ι) =>
    IsProperAncestor g i j ∧ IsProperAncestor h i j
  let Fix := fun (g h : ι → Finset ι) (i : ι) (x : Cfg k) (f : LocalInt k) =>
    ∀ j, ¬ Desc g h i j → f j = fun _ => x j
  let E := fun (P : (i : ι) → Cfg k → Fin (k i) → ℝ) (H : Cfg k → ℝ) (f : LocalInt k) =>
    ∑ c, localJoint P f c * H c
  let setI := fun (f : LocalInt k) (i : ι) (t : Fin (k i)) => Function.update f i (fun _ => t)
  have fixedRow (g h : ι → Finset ι) (p : CPDParam k g) (ag : IsAcyclic g)
      (i : ι) (x c : Cfg k) (f : LocalInt k) (t : Fin (k i))
      (clamp : Fix g h i x f) (nz : localJoint (cpdOf g p) (setI f i t) c ≠ 0) :
      cpdOf g p i c = cpdOf g p i x := by
    have same (j : g i) : c j.val = x j.val := by
      by_contra n
      have ji : j.val ≠ i := by
        intro eq
        have mem := j.property
        rw [eq] at mem
        exact ag i (.single mem)
      have fr := clamp j.val (fun d => ag i (d.1.tail j.property))
      apply nz
      apply Finset.prod_eq_zero (Finset.mem_univ j.val)
      simp [localCPD,setI,Function.update_of_ne ji,fr,Ne.symm n]
    have eq : (fun j : g i => c j.val) = fun j : g i => x j.val := funext same
    funext v
    simp only [cpdOf,eq]
  have probeRead (g h : ι → Finset ι) (p : CPDParam k g) (q : CPDParam k h)
      (ag : IsAcyclic g) (ah : IsAcyclic h)
      (np : ∀ j c, ∑ v, cpdOf g p j c v = 1) (nq : ∀ j c, ∑ v, cpdOf h q j c v = 1)
      (i : ι) (x : Cfg k) (a b : Fin (k i)) (f : LocalInt k) (H : Cfg k → ℝ)
      (clamp : Fix g h i x f) (same : ∀ z, E (cpdOf g p) H z = E (cpdOf h q) H z)
      (sig : E (cpdOf g p) H (setI f i a) ≠ E (cpdOf g p) H (setI f i b)) :
      cpdOf g p i x = cpdOf h q i x := by
    have rev : Fix h g i x f := fun j hj => clamp j (fun e => hj e.symm)
    funext v
    apply readGate _ _ np nq H f i v a b x same _ sig
    rintro R (rfl | rfl) c hn
    · by_cases z : localJoint (cpdOf g p) (setI f i a) c = 0
      · exact congrFun (fixedRow g h p ag i x c f b clamp (fun e => hn (z.trans e.symm))) v
      · exact congrFun (fixedRow g h p ag i x c f a clamp z) v
    · by_cases z : localJoint (cpdOf h q) (setI f i a) c = 0
      · exact congrFun (fixedRow h g q ah i x c f b rev (fun e => hn (z.trans e.symm))) v
      · exact congrFun (fixedRow h g q ah i x c f a rev z) v
  have extendProbe (g h : ι → Finset ι) (p : CPDParam k g) (ag : IsAcyclic g)
      (np : ∀ j c, ∑ v, cpdOf g p j c v = 1)
      (j i : ι) (edge : j ∈ g i) (edge' : j ∈ h i)
      (x : Cfg k) (t : Fin (k j)) (v a b : Fin (k i)) (f : LocalInt k) (H : Cfg k → ℝ)
      (clamp : Fix g h i x f)
      (sig : E (cpdOf g p) H (setI f i a) ≠ E (cpdOf g p) H (setI f i b))
      (diff : cpdOf g p i x v ≠ cpdOf g p i (Function.update x j t) v) :
      ∃ f', Fix g h j x f' ∧ E (cpdOf g p) H (setI f' j (x j)) ≠ E (cpdOf g p) H (setI f' j t) := by
    let P := cpdOf g p
    let F := fun (s : Fin (k j)) => setI f j s
    let T := fun (s : Fin (k j)) (op : Fin (k i) → Fin (k i)) =>
      E P H (Function.update (F s) i op)
    let lo := fun (_ : Fin (k i)) => b
    let hi := fun (_ : Fin (k i)) => a
    let gate := fun u => if u = v then a else b
    have ji : j ≠ i := by rintro rfl; exact ag _ (.single edge)
    have jf : f j = fun _ => x j := clamp j (fun d => ag i (d.1.tail edge))
    have Fx : F (x j) = f := by simp [F,setI,← jf]
    have vary (s : Fin (k j)) : Fix g h i (Function.update x j s) (F s) := by
      intro l hl
      by_cases e : l = j
      · subst l; simp [F,setI]
      · simp [F,setI,Function.update_of_ne e,clamp l hl]
    have calcT (s : Fin (k j)) : T s gate - T s lo =
        P i (Function.update x j s) v * (T s hi - T s lo) := by
      dsimp only [T,E]
      simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [← sub_mul,gate,hi,lo,gateJoint P np (F s) i v a b c]
      by_cases he : localJoint P (setI (F s) i a) c = localJoint P (setI (F s) i b) c
      · change localJoint P (Function.update (F s) i _) c = localJoint P (Function.update (F s) i _) c at he
        simp [he]
      · have eq : P i c = P i (Function.update x j s) := by
          by_cases z : localJoint P (setI (F s) i a) c = 0
          · exact fixedRow g h p ag i _ c _ b (vary s) (fun w => he (z.trans w.symm))
          · exact fixedRow g h p ag i _ c _ a (vary s) z
        rw [eq,mul_assoc]
    have old : T (x j) hi ≠ T (x j) lo := by simpa only [T,Fx,hi,lo] using sig
    obtain ⟨op,hop⟩ : ∃ op, T (x j) op ≠ T t op := by
      by_contra! same
      have e := calcT (x j)
      rw [Function.update_eq_self] at e
      simp only [same] at e old
      exact diff (mul_right_cancel₀ (sub_ne_zero.mpr old) (e.symm.trans (calcT t)))
    refine ⟨Function.update f i op, ?_, ?_⟩
    · intro l hl
      have li : l ≠ i := fun eq => hl (eq ▸ ⟨.single edge,.single edge'⟩)
      rw [Function.update_of_ne li]
      exact clamp l (fun ⟨d,e⟩ => hl ⟨d.head edge,e.head edge'⟩)
    · simpa only [T,F,setI,Function.update_comm ji] using hop
  let Good := fun (pa : ι → Finset ι) (p : CPDParam k pa) =>
    ∀ i j, j ∈ pa i → ∃ c c' : Cfg k, (∀ l, l ≠ j → c l = c' l) ∧
      cpdOf pa p i c ≠ cpdOf pa p i c'
  have readParents (pa : ι → Finset ι) (p : CPDParam k pa) (hg : Good pa p) (i j : ι) :
      j ∈ pa i ↔ ∃ c c' : Cfg k, (∀ l, l ≠ j → c l = c' l) ∧
      cpdOf pa p i c ≠ cpdOf pa p i c' := by
    refine ⟨hg i j, ?_⟩
    rintro ⟨c,c',ha,hd⟩
    by_contra hj
    have he : (fun l : pa i => c l.val) = fun l : pa i => c' l.val := by
      funext l
      exact ha _ (fun eq => hj (eq ▸ l.property))
    apply hd
    funext v
    simp only [cpdOf, he]
  have ancestorSubset (p q : ι → Finset ι)
      (parents : ∀ i ∈ ancU p paD paU, p i = q i) :
      ancU p paD paU ⊆ ancU q paD paU := by
    rintro j ⟨i, hi, h | h⟩
    · exact ⟨i,hi,Or.inl h⟩
    refine ⟨i,hi,Or.inr ?_⟩
    induction h using Relation.TransGen.head_induction_on with
    | single he => exact .single (parents i ⟨i,hi,Or.inl rfl⟩ ▸ he)
    | @head a c he path ih => exact ih.head (parents c ⟨i,hi,Or.inr path⟩ ▸ he)
  have rowsToParents (p q : ι → Finset ι) (x : CPDParam k p) (y : CPDParam k q)
      (hx : Good p x) (hy : Good q y) (i : ι) (he : cpdOf p x i = cpdOf q y i) :
      p i = q i := by
    ext j
    rw [readParents p x hx,readParents q y hy,he]
  let Candidates := fun (u : UParam k A paU) (O : Oracle k A) (pa : ι → Finset ι)
      (p : CPDParam k pa) => IsAcyclic pa ∧ Good pa p ∧ Function.Injective p ∧ ValidParam pa p ∧
      DomainDependent pa paD (utilOf paU u) ∧ IsOptimalOracle paD (cpdOf pa p) (utilOf paU u) O
  let F := fun u O => if h : ∃ pa p, Candidates u O pa p then
    (ancU h.choose paD paU, h.choose, cpdOf h.choose h.choose_spec.choose)
    else (∅, fun _ => ∅, fun _ _ _ => (0 : ℝ))
  refine ⟨F, ?_⟩
  intro pa hpa
  let I := (i : ι) × (PaCfg k pa i × Fin (k i - 1))
  have distinct (x y : I) (hxy : x ≠ y) :
      ∀ᵐ θ : CPDParam k pa × UParam k A paU, θ.1 x ≠ θ.1 y := by
    let L : CPDParam k pa →ₗ[ℝ] ℝ :=
      { toFun := fun p => p x - p y
        map_add' := by intro a b; dsimp; ring
        map_smul' := by intro r a; dsimp; ring }
    have proper : LinearMap.ker L ≠ ⊤ := by
      intro h
      let t : CPDParam k pa := fun z => if z = x then 1 else 0
      have ht : t ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
      change t x - t y = 0 at ht
      simp [t,hxy.symm] at ht
    have hz := Measure.addHaar_submodule volume (LinearMap.ker L) proper
    have hn : ∀ᵐ t ∂volume, t ∉ LinearMap.ker L := by
      rw [ae_iff]
      convert hz using 2
      ext z
      simp
    have good : ∀ᵐ t : CPDParam k pa, t x ≠ t y := hn.mono fun t ht he =>
      ht (show L t = 0 from sub_eq_zero.mpr he)
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae good
  have allPairs : ∀ᵐ θ : CPDParam k pa × UParam k A paU, ∀ x y : I, x ≠ y → θ.1 x ≠ θ.1 y := by
    simp only [ae_all_iff]
    intro x y
    by_cases h : x = y
    · simp [h]
    · simpa [h] using distinct x y h
  have generic : ∀ᵐ θ : CPDParam k pa × UParam k A paU, Good pa θ.1 := by
    filter_upwards [allPairs] with θ ht
    intro i j hj
    let c : Cfg k := fun l => ⟨0, by have := hk l; omega⟩
    let c' : Cfg k := fun l => ⟨if l = j then 1 else 0, by split <;> have := hk l <;> omega⟩
    let v : Fin (k i - 1) := ⟨0, by have := hk i; omega⟩
    let x : I := ⟨i, (fun l => c l.val, v)⟩
    let y : I := ⟨i, (fun l => c' l.val, v)⟩
    have ne : x ≠ y := by
      intro h
      let read : I → ℕ := fun z => if hj' : j ∈ pa z.1 then (z.2.1 ⟨j,hj'⟩).val else 0
      have he := congrArg read h
      simp [read,x,y,hj,c,c'] at he
    refine ⟨c,c',fun l hl => by simp [c,c',hl], ?_⟩
    intro eq
    apply ht x y ne
    have he := congrFun eq (c i)
    simpa [cpdOf,c,x,y,v,show 1 < k i from hk i] using he
  let X := (j : ↥paU) → Fin (k j)
  have utilGeneric : ∀ᵐ θ : CPDParam k pa × UParam k A paU,
      ∀ a b : A, a ≠ b → ∀ x : X, θ.2 a x ≠ θ.2 b x ∧
      ∀ y : X, x ≠ y → θ.2 a x - θ.2 b x ≠ θ.2 a y - θ.2 b y := by
    let coord (a : A) (x : X) : UParam k A paU →ₗ[ℝ] ℝ :=
      { toFun := fun u => u a x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have avoid (L : UParam k A paU →ₗ[ℝ] ℝ) (h : ∃ u, L u ≠ 0) :
        ∀ᵐ θ : CPDParam k pa × UParam k A paU, L θ.2 ≠ 0 := by
      have hp : LinearMap.ker L ≠ ⊤ := by
        intro e
        obtain ⟨u,hu⟩ := h
        exact hu (show u ∈ LinearMap.ker L from e.symm ▸ Submodule.mem_top)
      have ha : ∀ᵐ u ∂volume, u ∉ LinearMap.ker L := by
        rw [ae_iff]
        convert Measure.addHaar_submodule volume (LinearMap.ker L) hp using 2
        ext u
        simp
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.tendsto_ae ha
    simp only [ae_all_iff]
    intro a b hab x
    let u : UParam k A paU := fun d z => if d = a ∧ z = x then 1 else 0
    have hx := avoid (coord a x - coord b x) ⟨u,by simp [coord,u,hab.symm]⟩
    have hy (y : X) (hxy : x ≠ y) := avoid
      ((coord a x - coord b x) - (coord a y - coord b y))
      ⟨u,by simp [coord,u,hab.symm,hxy.symm]⟩
    apply Filter.Eventually.and
    · simpa [coord,sub_ne_zero] using hx
    · rw [ae_all_iff]
      intro y
      by_cases e : x = y
      · simp [e]
      · simpa [coord,e,sub_ne_zero] using hy y e
  unfold F
  filter_upwards [generic,utilGeneric,allPairs] with θ hg hu hdist
  intro hv hd O ho
  have hc : Candidates θ.2 O pa θ.1 := ⟨hpa,hg,fun _ _ e => not_not.mp (fun n => hdist _ _ n e),hv,hd,ho⟩
  let hex : ∃ q p, Candidates θ.2 O q p := ⟨pa,θ.1,hc⟩
  rw [dif_pos hex]
  let q := hex.choose
  let y := hex.choose_spec.choose
  have hy : Candidates θ.2 O q y := hex.choose_spec.choose_spec
  suffices rows : ∀ i ∈ ancU pa paD paU ∪ ancU q paD paU, cpdOf pa θ.1 i = cpdOf q y i by
    have pe (i) (hi : i ∈ ancU pa paD paU ∪ ancU q paD paU) :=
      rowsToParents pa q θ.1 y hg hy.2.1 i (rows i hi)
    exact ⟨Set.Subset.antisymm (ancestorSubset q pa fun i hi => (pe i (Or.inr hi)).symm)
      (ancestorSubset pa q fun i hi => pe i (Or.inl hi)),
      fun i hi => ⟨(pe i (Or.inl hi)).symm,(rows i (Or.inl hi)).symm⟩⟩
  have normRow (g : ι → Finset ι) (t : CPDParam k g) (i : ι) (c : Cfg k) :
      ∑ v, cpdOf g t i c v = 1 := by
    have below (j n : ℕ) (h : j+1 < n) : j < n-1 := by omega
    have aux (n : ℕ) (hn : 0 < n) (p : Fin (n-1) → ℝ) :
        (∑ v : Fin n, if h : v.val + 1 < n then p ⟨v.val,below _ _ h⟩ else 1 - ∑ j, p j) = 1 := by
      cases n with
      | zero => omega
      | succ n => rw [Fin.sum_univ_castSucc]; simp
    exact aux (k i) (by have := hk i; omega) _
  have recover (g h : ι → Finset ι) (p : CPDParam k g) (r : CPDParam k h)
      (cg : Candidates θ.2 O g p) (ch : Candidates θ.2 O h r) :
      ∀ i ∈ ancU g paD paU, cpdOf g p i = cpdOf h r i := by
    let W := fun (i : ι) => ∀ (x : Cfg k) (o : Fin (k i)), x i ≠ o →
      ∃ (H : Cfg k → ℝ) (f : LocalInt k), Fix g h i x f ∧
        (∀ z, E (cpdOf g p) H z = E (cpdOf h r) H z) ∧
        E (cpdOf g p) H (setI f i (x i)) ≠ E (cpdOf g p) H (setI f i o)
    have other (i : ι) (z : Fin (k i)) : ∃ o, z ≠ o := by
      let a : Fin (k i) := ⟨0,by have := hk i; omega⟩
      let b : Fin (k i) := ⟨1,by have := hk i; omega⟩
      by_cases e : z = a
      · exact ⟨b,by rw [e]; intro he; have := congrArg Fin.val he; simp [a,b] at this⟩
      · exact ⟨a,e⟩
    have readW (i) (wi : W i) : cpdOf g p i = cpdOf h r i := by
      funext x
      obtain ⟨o,no⟩ := other i (x i)
      obtain ⟨H,f,cl,eq,sig⟩ := wi x o no
      exact probeRead g h p r cg.1 ch.1 (normRow g p) (normRow h r) i x _ o f H cl eq sig
    have base (i : ι) (hi : i ∈ paU ∪ paD) : W i := by
      intro x o ne
      let z := x i
      let S : Finset ι := if i ∈ paU then ∅ else {i}
      have hs : S ⊆ paD := by
        by_cases h : i ∈ paU
        · simp [S,h]
        · simpa [S,h] using (Finset.mem_union.mp hi).resolve_left h
      have dis : Disjoint S paU := by by_cases h : i ∈ paU <;> simp [S,h]
      let c₀ := Function.update x i z
      obtain ⟨a,b,hab,he⟩ := sharedContrast θ.2 O g h p r cg.2.2.2.2.1 cg.2.2.2.2.2 ch.2.2.2.2.2 S hs dis c₀
      let H := fun c => if AgreeOn S c₀ c then utilOf paU θ.2 a c - utilOf paU θ.2 b c else 0
      let f : LocalInt k := fun j _ => x j
      refine ⟨H,f,fun _ _ => rfl,?_,?_⟩
      · intro g
        have distrib (e : Prop) [Decidable e] (s t : ℝ) : (if e then s - t else 0) = (if e then s else 0) - (if e then t else 0) := by by_cases h : e <;> simp [h]
        simpa [E,H,ctxUtil,Finset.sum_filter,mul_sub,distrib,Finset.sum_sub_distrib,mul_ite] using he g
      · have val (w : Fin (k i)) : E (cpdOf g p) H (setI f i w) = H (Function.update x i w) := by
          have eq : setI f i w = fun j _ => Function.update x i w j := by
            funext j v
            by_cases hj : j = i
            · subst j; simp [setI]
            · simp [setI,f,Function.update_of_ne hj]
          simp [E,eq,hard _ (normRow g p)]
        rw [val,val]
        change H (Function.update x i z) ≠ H (Function.update x i o)
        by_cases h : i ∈ paU
        · have differ : (fun j : paU => Function.update x i z j.val) ≠
              fun j : paU => Function.update x i o j.val := by
            intro eq
            exact ne (by simpa using congrFun eq ⟨i,h⟩)
          simpa [H,S,h,AgreeOn,utilOf,z] using (hu a b hab _).2 _ differ
        · have h0 : AgreeOn S c₀ (Function.update x i z) := fun _ _ => rfl
          have h1 : ¬ AgreeOn S c₀ (Function.update x i o) := by
            intro e
            exact ne (by simpa [c₀] using e i (by simp [S,h]))
          simpa only [H,if_pos h0,if_neg h1,utilOf,sub_ne_zero] using (hu a b hab (fun j => Function.update x i z j.val)).1
    have step (j i : ι) (edge : j ∈ g i) (wi : W i) : W j := by
      have eqp := rowsToParents g h p r cg.2.1 ch.2.1 i (readW i wi)
      have ej : j ∈ h i := eqp ▸ edge
      intro x t nt
      obtain ⟨o,no⟩ := other i (x i)
      obtain ⟨H,f,cl,eq,sig⟩ := wi x o no
      let v : Fin (k i) := ⟨0,by have := hk i; omega⟩
      have diff : cpdOf g p i x v ≠ cpdOf g p i (Function.update x j t) v := by
        intro he
        let l : Fin (k i - 1) := ⟨0,by have := hk i; omega⟩
        let L : (a : ι) × (PaCfg k g a × Fin (k a - 1)) := ⟨i,(fun u => x u.val,l)⟩
        let R : (a : ι) × (PaCfg k g a × Fin (k a - 1)) := ⟨i,(fun u => Function.update x j t u.val,l)⟩
        have idx : L = R := cg.2.2.1 (by simpa [L,R,l,v,cpdOf,show 1 < k i from hk i] using he)
        let obs := fun (z : (a : ι) × (PaCfg k g a × Fin (k a - 1))) =>
          if mem : j ∈ g z.1 then (z.2.1 ⟨j,mem⟩).val else 0
        apply nt
        apply Fin.ext
        simpa [obs,L,R,edge] using congrArg obs idx
      obtain ⟨f',cl',sig'⟩ := extendProbe g h p cg.1 (normRow g p) j i edge ej x t v _ o f H cl sig diff
      exact ⟨H,f',cl',eq,sig'⟩
    rintro i ⟨b,hb,rfl | path⟩
    · exact readW _ (base _ hb)
    apply readW
    induction path using Relation.TransGen.head_induction_on with
    | single e => exact step _ _ e (base _ hb)
    | head e _ ih => exact step _ _ e ih
  intro i hi
  rcases hi with l | r
  · exact recover pa q θ.1 y hc hy i l
  · exact (recover q pa y θ.1 hy hc i r).symm

end RobustAgentsCausal
