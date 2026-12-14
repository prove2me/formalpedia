-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.Supplement.proposition_4_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:44:25.019878+00:00
-- url     : https://prove2.me/submissions/630ff5e5-8c90-429d-8d6d-03bdd0c18795

import Definitions.hex_9a.hex_d6.Def_DetSupportRank_DeterminantSupport_Supplement_ElementaryMultisymmetric
import Definitions.hex_bf.hex_59.Def_DetSupportRank_DeterminantSupport_Supplement_AnalyticRank
import Definitions.hex_ac.hex_a7.Def_DetSupportRank_DeterminantSupport_Supplement_GowersPower

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport.Supplement

namespace P2M_6b6d0d66

variable {F : Type*} [Field F]

def E {N n : ℕ} (h : Fin N → Fin n → F) : F := ∑ a : Fin N ↪ Fin n, ∏ i, h i (a i)

def gram {k n : ℕ} (h : Fin k → Fin n → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => h i ⬝ᵥ h j

theorem E_eq_sum_inj {N n : ℕ} (h : Fin N → Fin n → F) :
    E h = ∑ κ ∈ (Finset.univ.filter (fun κ : Fin N → Fin n => Function.Injective κ)),
      ∏ i, h i (κ i) := by
  unfold E
  refine Finset.sum_bij' (fun a _ => ⇑a) (fun κ hκ => ⟨κ, (Finset.mem_filter.mp hκ).2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a _; simp [a.injective]
  · intro κ _; simp
  · intro a _; rfl
  · intro κ _; rfl
  · intro a _; rfl

/-- linear combination of rows -/
def S {k n : ℕ} (g : Fin k → Fin n → F) : (Fin k → F) →ₗ[F] (Fin n → F) where
  toFun c := ∑ i, c i • g i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

theorem S_apply {k n : ℕ} (g : Fin k → Fin n → F) (c : Fin k → F) :
    S g c = ∑ i, c i • g i := rfl

def K {k n : ℕ} (g : Fin k → Fin n → F) : Submodule F (Fin k → F) :=
  LinearMap.ker (gram g).mulVecLin

def cork {k n : ℕ} (g : Fin k → Fin n → F) : ℕ := Module.finrank F (K g)

theorem dot_S {k n : ℕ} (g : Fin k → Fin n → F) (c : Fin k → F) (u : Fin n → F) :
    u ⬝ᵥ S g c = ∑ i, c i * (u ⬝ᵥ g i) := by
  rw [S_apply, dotProduct_sum]
  simp [dotProduct_smul]

theorem gram_mulVec {k n : ℕ} (g : Fin k → Fin n → F) (c : Fin k → F) :
    Matrix.mulVec (gram g) c = fun i => g i ⬝ᵥ S g c := by
  ext i
  rw [dot_S]
  simp only [Matrix.mulVec, gram, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem mem_K {k n : ℕ} (g : Fin k → Fin n → F) (c : Fin k → F) :
    c ∈ K g ↔ ∀ i, g i ⬝ᵥ S g c = 0 := by
  simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, gram_mulVec, funext_iff,
    Pi.zero_apply]

theorem S_snoc {k n : ℕ} (g : Fin k → Fin n → F) (x : Fin n → F) (c : Fin k → F) (t : F) :
    S (Fin.snoc g x : Fin (k+1) → Fin n → F) (Fin.snoc c t) = S g c + t • x := by
  simp [S_apply, Fin.sum_univ_castSucc]

theorem mem_K_snoc {k n : ℕ} (g : Fin k → Fin n → F) (x : Fin n → F) (v : Fin (k+1) → F) :
    v ∈ K (Fin.snoc g x : Fin (k+1) → Fin n → F) ↔
      (∀ i, g i ⬝ᵥ S (Fin.snoc g x : Fin (k+1) → Fin n → F) v = 0) ∧
        x ⬝ᵥ S (Fin.snoc g x : Fin (k+1) → Fin n → F) v = 0 := by
  rw [mem_K, Fin.forall_fin_succ']
  simp

/-- extension by zero -/
def ι (k : ℕ) : (Fin k → F) →ₗ[F] (Fin (k+1) → F) where
  toFun c := Fin.snoc c 0
  map_add' a b := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' r a := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem ι_apply (k : ℕ) (c : Fin k → F) : ι k c = Fin.snoc c 0 := rfl

theorem ι_injective (k : ℕ) : Function.Injective (ι (F := F) k) := by
  intro a b hab
  ext i
  have := congrFun hab (Fin.castSucc i)
  simpa [ι_apply] using this

theorem finrank_le_of_inj {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (B : Submodule F W) (f : V →ₗ[F] W) (hf : Function.Injective f) (hB : ∀ v, f v ∈ B) :
    Module.finrank F V ≤ Module.finrank F B :=
  LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict B hB)
    (fun a b hab => hf (by simpa using congrArg Subtype.val hab))

/-- L1 -/
theorem cork_snoc_ge {k n : ℕ} (g : Fin k → Fin n → F) (x : Fin n → F) :
    cork g ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F) + 1 := by
  let φ : (Fin k → F) →ₗ[F] F :=
    { toFun := fun c => x ⬝ᵥ S g c
      map_add' := fun a b => by simp [dotProduct_add]
      map_smul' := fun r a => by simp [dotProduct_smul] }
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K g) (LinearMap.ker φ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have h4 : Module.finrank F ↥(K g ⊔ LinearMap.ker φ) ≤ k := by
    have := Submodule.finrank_le (K g ⊔ LinearMap.ker φ)
    simpa using this
  have h5 : Module.finrank F ↥(K g ⊓ LinearMap.ker φ) ≤
      cork (Fin.snoc g x : Fin (k+1) → Fin n → F) := by
    refine finrank_le_of_inj _ ((ι k).comp (K g ⊓ LinearMap.ker φ).subtype)
      ((ι_injective k).comp Subtype.val_injective) ?_
    rintro ⟨c, hc1, hc2⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, ι_apply]
    rw [mem_K_snoc, S_snoc, zero_smul, add_zero]
    exact ⟨(mem_K g c).mp hc1, hc2⟩
  simp only [Module.finrank_fin_fun] at h2
  unfold cork at h5 ⊢
  omega

/-- rank–nullity for a matrix with m rows -/
theorem finrank_ker_mulVecLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    n ≤ Module.finrank F (LinearMap.ker M.mulVecLin) + m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : Module.finrank F (LinearMap.range M.mulVecLin) ≤ m := by
    have := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    simpa using this
  simp only [Module.finrank_fin_fun] at h1
  omega

theorem KC2 {k n : ℕ} (g : Fin k → Fin n → F) (u : Fin n → F) (hu : ∀ i, g i ⬝ᵥ u = 0)
    (w : Fin k → F) (c : Fin k → F) (hc : c ∈ K g) :
    ι k c ∈ K (Fin.snoc g (u + S g w) : Fin (k+1) → Fin n → F) := by
  have hc' := (mem_K g c).mp hc
  rw [ι_apply, mem_K_snoc, S_snoc, zero_smul, add_zero]
  refine ⟨hc', ?_⟩
  have hu' : ∀ i, u ⬝ᵥ g i = 0 := fun i => by rw [dotProduct_comm]; exact hu i
  have hc'' : ∀ i, S g c ⬝ᵥ g i = 0 := fun i => by rw [dotProduct_comm]; exact hc' i
  rw [add_dotProduct, dot_S, dotProduct_comm (S g w), dot_S]
  simp [hu', hc'']

theorem KC3 [CharP F 2] {k n : ℕ} (g : Fin k → Fin n → F) (u : Fin n → F)
    (hu : ∀ i, g i ⬝ᵥ u = 0) (hu1 : ∑ j, u j = 0) (w : Fin k → F) :
    (Fin.snoc w 1 : Fin (k+1) → F) ∈ K (Fin.snoc g (u + S g w) : Fin (k+1) → Fin n → F) := by
  have hS : S (Fin.snoc g (u + S g w) : Fin (k+1) → Fin n → F) (Fin.snoc w 1) = u := by
    rw [S_snoc, one_smul]
    ext j
    simp only [Pi.add_apply]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [mem_K_snoc, hS]
  refine ⟨hu, ?_⟩
  have huu : u ⬝ᵥ u = 0 := by
    have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : (∑ j, u j) ^ 2 = ∑ j, u j ^ 2 := sum_pow_char _ _ _
    rw [hu1, zero_pow two_ne_zero] at h2
    simp only [dotProduct, ← sq]
    exact h2.symm
  have hu' : ∀ i, u ⬝ᵥ g i = 0 := fun i => by rw [dotProduct_comm]; exact hu i
  rw [add_dotProduct, dotProduct_comm (S g w), dot_S]
  simp [huu, hu']

theorem GLem {k n : ℕ} (g : Fin k → Fin n → F) (U : Submodule F (Fin n → F))
    (hU : ∀ u ∈ U, ∀ i, g i ⬝ᵥ u = 0) :
    ∃ R : Submodule F (Fin n → F), Module.finrank F U + k ≤ Module.finrank F R + cork g ∧
      ∀ x ∈ R, ∃ u ∈ U, ∃ w, x = u + S g w := by
  let Φ : (↥U × (Fin k → F)) →ₗ[F] (Fin n → F) := (U.subtype).coprod (S g)
  refine ⟨LinearMap.range Φ, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
    have h2 : Module.finrank F (LinearMap.ker Φ) ≤ cork g := by
      refine finrank_le_of_inj (V := ↥(LinearMap.ker Φ)) (K g)
        ((LinearMap.snd F ↥U (Fin k → F)).comp (LinearMap.ker Φ).subtype) ?_ ?_
      · rintro ⟨⟨u, w⟩, hp⟩ ⟨⟨u', w'⟩, hp'⟩ h
        have e1 : (u : Fin n → F) + S g w = 0 := hp
        have e2 : (u' : Fin n → F) + S g w' = 0 := hp'
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearMap.snd_apply] at h
        subst h
        have : u = u' := Subtype.ext (add_right_cancel (e1.trans e2.symm))
        subst this; rfl
      · rintro ⟨⟨u, w⟩, hp⟩
        have e1 : (u : Fin n → F) + S g w = 0 := hp
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearMap.snd_apply]
        rw [mem_K]
        intro i
        have : S g w = -(u : Fin n → F) := eq_neg_of_add_eq_zero_right e1
        rw [this, dotProduct_neg, hU u u.2 i, neg_zero]
    omega
  · rintro x ⟨⟨u, w⟩, rfl⟩
    exact ⟨u, u.2, w, rfl⟩

theorem card_filter_ge_of_submodule [Fintype F] {n : ℕ} (R : Submodule F (Fin n → F))
    (P : (Fin n → F) → Prop) [DecidablePred P] (hP : ∀ x ∈ R, P x) :
    Fintype.card F ^ Module.finrank F R ≤ (Finset.univ.filter P).card := by
  classical
  rw [← Module.card_eq_pow_finrank (K := F) (V := R), ← Fintype.card_subtype]
  exact Fintype.card_le_of_injective (fun r => ⟨r.1, hP r.1 r.2⟩)
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

theorem L2 [Fintype F] {k n : ℕ} (g : Fin k → Fin n → F) :
    Fintype.card F ^ n ≤ Fintype.card F ^ cork g *
      (Finset.univ.filter (fun x => cork g ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F))).card := by
  have hU : ∀ u ∈ LinearMap.ker (Matrix.mulVecLin (g : Matrix (Fin k) (Fin n) F)),
      ∀ i, g i ⬝ᵥ u = 0 := by
    intro u hu i
    have h' : g i ⬝ᵥ u = 0 := congrFun (LinearMap.mem_ker.mp hu) i
    exact h'
  obtain ⟨R, hR1, hR2⟩ := GLem g _ hU
  have hdim := finrank_ker_mulVecLin (g : Matrix (Fin k) (Fin n) F)
  have hcard : Fintype.card F ^ Module.finrank F R ≤ (Finset.univ.filter
      (fun x => cork g ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F))).card := by
    apply card_filter_ge_of_submodule R
    intro x hx
    obtain ⟨u, hu, w, rfl⟩ := hR2 x hx
    exact finrank_le_of_inj _ ((ι k).comp (K g).subtype)
      ((ι_injective k).comp Subtype.val_injective) (fun c => KC2 g u (hU u hu) w c c.2)
  calc Fintype.card F ^ n ≤ Fintype.card F ^ (cork g + Module.finrank F R) :=
        Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ = _ := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

theorem L3 [CharP F 2] [Fintype F] {k n : ℕ} (g : Fin k → Fin n → F) :
    Fintype.card F ^ n ≤ Fintype.card F ^ (cork g + 1) *
      (Finset.univ.filter
        (fun x => cork g + 1 ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F))).card := by
  let M : Matrix (Fin (k+1)) (Fin n) F := Fin.snoc g (fun _ => 1)
  have hU : ∀ u ∈ LinearMap.ker (Matrix.mulVecLin M), (∀ i, g i ⬝ᵥ u = 0) ∧ ∑ j, u j = 0 := by
    intro u hu
    have h := LinearMap.mem_ker.mp hu
    refine ⟨fun i => ?_, ?_⟩
    · have h' : (M (Fin.castSucc i)) ⬝ᵥ u = 0 := congrFun h (Fin.castSucc i)
      simpa [M] using h'
    · have h' : (M (Fin.last k)) ⬝ᵥ u = 0 := congrFun h (Fin.last k)
      simpa [M, dotProduct] using h'
  obtain ⟨R, hR1, hR2⟩ := GLem g _ (fun u hu => (hU u hu).1)
  have hdim := finrank_ker_mulVecLin M
  have hcard : Fintype.card F ^ Module.finrank F R ≤ (Finset.univ.filter
      (fun x => cork g + 1 ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F))).card := by
    apply card_filter_ge_of_submodule R
    intro x hx
    obtain ⟨u, hu, w, rfl⟩ := hR2 x hx
    let f : (↥(K g) × F) →ₗ[F] (Fin (k+1) → F) :=
      ((ι k).comp (K g).subtype).coprod (LinearMap.toSpanSingleton F _ (Fin.snoc w 1))
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨c, t⟩ h
      have hlast := congrFun h (Fin.last k)
      simp [f, ι_apply] at hlast
      subst hlast
      have hc : (c : Fin k → F) = 0 := by
        ext i
        have := congrFun h (Fin.castSucc i)
        simpa [f, ι_apply] using this
      ext <;> simp [hc]
    have := finrank_le_of_inj _ f hf (fun p => by
      rcases p with ⟨c, t⟩
      simp only [f, LinearMap.coprod_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, LinearMap.toSpanSingleton_apply]
      exact Submodule.add_mem _ (KC2 g u (hU u hu).1 w c c.2)
        (Submodule.smul_mem _ t (KC3 g u (hU u hu).1 (hU u hu).2 w)))
    rw [Module.finrank_prod, Module.finrank_self] at this
    exact this
  calc Fintype.card F ^ n ≤ Fintype.card F ^ (cork g + 1 + Module.finrank F R) :=
        Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ = _ := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

theorem step [CharP F 2] [Fintype F] {k n : ℕ} (g : Fin k → Fin n → F) (t : ℕ)
    (ht : t ≤ cork g + 1) :
    Fintype.card F ^ n ≤ Fintype.card F ^ t *
      (Finset.univ.filter (fun x => t ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F))).card := by
  rcases Nat.lt_or_ge t (cork g) with h | h
  · have hall : Finset.univ.filter (fun x => t ≤ cork (Fin.snoc g x : Fin (k+1) → Fin n → F))
        = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro x _
      have := cork_snoc_ge g x
      omega
    rw [hall, Finset.card_univ]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (pow_pos Fintype.card_pos _)
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; exact L2 g
    · have : t = cork g + 1 := by omega
      subst this; exact L3 g

theorem arith_two {ι : Type*} [Fintype ι] (q n : ℕ) (S1 : Finset ι) (N : ι → ℕ)
    (h1 : q ^ n ≤ q ^ 1 * S1.card) (h2 : ∀ x ∈ S1, q ^ n ≤ q ^ 2 * N x) :
    q ^ (2 * n) ≤ q ^ 3 * ∑ x, N x := by
  calc q ^ (2 * n) = q ^ n * q ^ n := by ring
    _ ≤ (q ^ 1 * S1.card) * q ^ n := Nat.mul_le_mul_right _ h1
    _ = q * ∑ x ∈ S1, q ^ n := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ q * ∑ x ∈ S1, q ^ 2 * N x := Nat.mul_le_mul_left _ (Finset.sum_le_sum h2)
    _ = q ^ 3 * ∑ x ∈ S1, N x := by rw [← Finset.mul_sum]; ring
    _ ≤ q ^ 3 * ∑ x, N x :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [DecidablePred (fun p : α × β => P p.1 p.2)] [∀ a, DecidablePred (P a)] :
    (Finset.univ.filter (fun p : α × β => P p.1 p.2)).card =
      ∑ a, (Finset.univ.filter (P a)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem two_step [CharP F 2] [Fintype F] {m n : ℕ} (h : Fin m → Fin n → F) :
    Fintype.card F ^ (2 * n) ≤ Fintype.card F ^ 3 *
      (Finset.univ.filter (fun p : (Fin n → F) × (Fin n → F) =>
        2 ≤ cork (Fin.snoc (Fin.snoc h p.1 : Fin (m+1) → Fin n → F) p.2 :
          Fin (m+2) → Fin n → F))).card := by
  rw [card_filter_prod (fun x y => 2 ≤ cork (Fin.snoc (Fin.snoc h x : Fin (m+1) → Fin n → F) y :
          Fin (m+2) → Fin n → F))]
  refine arith_two _ _ (Finset.univ.filter (fun x => 1 ≤ cork (Fin.snoc h x : Fin (m+1) → Fin n → F)))
    _ (step h 1 (by omega)) ?_
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact step _ 2 (by omega)

theorem sum_snoc {m : ℕ} {V M : Type*} [Fintype V] [AddCommMonoid M] (G : (Fin (m+1) → V) → M) :
    ∑ g, G g = ∑ h : Fin m → V, ∑ x, G (Fin.snoc h x) := by
  rw [← (Fin.snocEquiv (fun _ => V)).sum_comp, Fintype.sum_prod_type_right]
  rfl

theorem card_filter_snoc {m : ℕ} {V : Type*} [Fintype V] (P : (Fin (m+1) → V) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ h : Fin m → V, (Finset.univ.filter (fun x => P (Fin.snoc h x))).card := by
  rw [Finset.card_filter, sum_snoc]
  simp only [Finset.card_filter]

theorem count_cork [CharP F 2] [Fintype F] {m n : ℕ} :
    Fintype.card F ^ (n * (m + 2)) ≤ Fintype.card F ^ 3 *
      (Finset.univ.filter (fun g : Fin (m+2) → Fin n → F => 2 ≤ cork g)).card := by
  rw [card_filter_snoc (V := Fin n → F) (m := m+1) (fun g => 2 ≤ cork g)]
  rw [sum_snoc (V := Fin n → F) (m := m) (fun h' : Fin (m+1) → Fin n → F =>
    (Finset.univ.filter (fun y => 2 ≤ cork (Fin.snoc h' y : Fin (m+2) → Fin n → F))).card)]
  rw [Finset.mul_sum]
  calc Fintype.card F ^ (n * (m + 2)) = ∑ _h : Fin m → Fin n → F, Fintype.card F ^ (2 * n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun h _ => ?_)
        rw [← card_filter_prod (fun x y => 2 ≤ cork (Fin.snoc (Fin.snoc h x : Fin (m+1) → Fin n → F) y :
          Fin (m+2) → Fin n → F))]
        exact two_step h

theorem perm_of_surj {d : ℕ} (f : Fin d → Option (Fin d)) (hf : ∀ i, ∃ k, f k = some i) :
    ∃ π : Equiv.Perm (Fin d), ∀ k, f k = some (π k) := by
  choose kf hkf using hf
  have hinj : Function.Injective kf := by
    intro i i' h
    have := (hkf i).symm.trans ((congrArg f h).trans (hkf i'))
    exact Option.some_injective _ this
  have hbij : Function.Bijective kf := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨(Equiv.ofBijective kf hbij).symm, fun k => ?_⟩
  have h1 : kf ((Equiv.ofBijective kf hbij).symm k) = k :=
    Equiv.ofBijective_apply_symm_apply kf hbij k
  conv_lhs => rw [← h1]
  exact hkf _

section CharTwo
variable [CharP F 2]

theorem sign_smul_char2 {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : F) : Equiv.Perm.sign σ • x = x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]

theorem det_char2 {N : ℕ} (M : Matrix (Fin N) (Fin N) F) :
    M.det = ∑ σ : Equiv.Perm (Fin N), ∏ i, M (σ i) i := by
  rw [Matrix.det_apply]
  exact Finset.sum_congr rfl (fun σ _ => sign_smul_char2 σ _)

theorem E_sq {N n : ℕ} (h : Fin N → Fin n → F) : E h ^ 2 = (gram h).det := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- left side
  have hL : E h ^ 2 = ∑ κ ∈ (Finset.univ.filter (fun κ : Fin N → Fin n => Function.Injective κ)),
      ∏ i, (h i (κ i) * h i (κ i)) := by
    rw [E_eq_sum_inj, sum_pow_char]
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    rw [← Finset.prod_pow]; simp [sq]
  rw [hL, det_char2]
  simp only [gram, Matrix.of_apply, dotProduct]
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Fintype.piFinset_univ]
  -- now: ∑ κ, ∑ σ, ∏ i, h (σ i) (κ i) * h i (κ i)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun κ : Fin N → Fin n => Function.Injective κ)]
  have hnoninj : ∑ κ ∈ Finset.univ.filter (fun κ : Fin N → Fin n => ¬ Function.Injective κ),
      ∑ σ : Equiv.Perm (Fin N), ∏ i, h (σ i) (κ i) * h i (κ i) = 0 := by
    refine Finset.sum_eq_zero (fun κ hκ => ?_)
    have hκ' : ¬ Function.Injective κ := (Finset.mem_filter.mp hκ).2
    have : ∀ σ : Equiv.Perm (Fin N), ∏ i, h (σ i) (κ i) * h i (κ i) =
        (∏ i, h i (κ i)) * ∏ i, (Matrix.of fun r c => h r (κ c)) (σ i) i := by
      intro σ; rw [Finset.prod_mul_distrib, mul_comm]; rfl
    simp_rw [this, ← Finset.mul_sum, ← det_char2]
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, κ i = κ j ∧ i ≠ j := by
      by_contra hc
      exact hκ' (fun i j hij => by_contra (fun hne => hc ⟨i, j, hij, hne⟩))
    rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hij]), mul_zero]
  rw [hnoninj, add_zero]
  have hsplit : ∀ κ : Fin N → Fin n, ∑ σ : Equiv.Perm (Fin N), ∏ i, h (σ i) (κ i) * h i (κ i) =
      ∏ i, (h i (κ i) * h i (κ i)) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), ∏ i, h (σ i) (κ i) * h i (κ i) := by
    intro κ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N)))]
    simp only [Equiv.Perm.one_apply]
  rw [Finset.sum_congr rfl (fun κ _ => hsplit κ), Finset.sum_add_distrib]
  suffices hz : ∑ κ ∈ Finset.univ.filter (fun κ : Fin N → Fin n => Function.Injective κ),
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), ∏ i, h (σ i) (κ i) * h i (κ i) = 0 by
    rw [hz, add_zero]
  rw [← Finset.sum_product' (f := fun (κ : Fin N → Fin n) (σ : Equiv.Perm (Fin N)) => ∏ i, h (σ i) (κ i) * h i (κ i))]
  refine Finset.sum_involution (fun p _ => (p.1 ∘ ⇑(p.2⁻¹), p.2⁻¹)) ?_ ?_ ?_ ?_
  · rintro ⟨κ, σ⟩ _
    have : (∏ i, h ((σ⁻¹ : Equiv.Perm (Fin N)) i) ((κ ∘ ⇑(σ⁻¹)) i) * h i ((κ ∘ ⇑(σ⁻¹)) i)) =
        ∏ i, h (σ i) (κ i) * h i (κ i) := by
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp [mul_comm]
    simp only
    rw [this, CharTwo.add_self_eq_zero]
  · rintro ⟨κ, σ⟩ hp _ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, and_true] at hp
    obtain ⟨hκ, hσ⟩ := hp
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, _⟩ := heq
    apply hσ
    have h3 : σ⁻¹ = 1 := Equiv.ext (fun i => hκ (congrFun h1 i))
    exact inv_eq_one.mp h3
  · rintro ⟨κ, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, and_true] at hp ⊢
    exact ⟨hp.1.comp (Equiv.injective _), fun h => hp.2 (inv_eq_one.mp h)⟩
  · rintro ⟨κ, σ⟩ _
    simp only [inv_inv, Prod.mk.injEq, and_true]
    funext i; simp

theorem SI {d : ℕ} (a : Fin d → F) (B : Fin d → Fin d → F) :
    ∑ ω : Fin d → Bool, ∏ k, (a k + ∑ i, (if ω i then B i k else 0)) =
      ∑ π : Equiv.Perm (Fin d), ∏ k, B (π k) k := by
  let c : (Fin d → Bool) → Option (Fin d) → Fin d → F := fun ω o k =>
    o.elim (a k) (fun i => if ω i then B i k else 0)
  let r : Option (Fin d) → Fin d → F := fun o k => o.elim (a k) (fun i => B i k)
  have h1 : ∀ ω, ∏ k, (a k + ∑ i, (if ω i then B i k else 0)) =
      ∑ f : Fin d → Option (Fin d), ∏ k, c ω (f k) k := by
    intro ω
    have : ∀ k, a k + ∑ i, (if ω i then B i k else 0) = ∑ o : Option (Fin d), c ω o k := by
      intro k; rw [Fintype.sum_option]; rfl
    simp_rw [this]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin d → Option (Fin d), ∑ ω : Fin d → Bool, ∏ k, c ω (f k) k =
      if (∀ i, ∃ k, f k = some i) then ∏ k, r (f k) k else 0 := by
    intro f
    split_ifs with hs
    · rw [Finset.sum_eq_single (fun _ => true)]
      · refine Finset.prod_congr rfl (fun k _ => ?_)
        rcases f k with _ | i <;> simp [c, r]
      · intro ω _ hω
        obtain ⟨i, hi⟩ : ∃ i, ω i = false := by
          by_contra hne
          apply hω
          funext i
          cases h : ω i
          · exact absurd ⟨i, h⟩ hne
          · rfl
        obtain ⟨k, hk⟩ := hs i
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp [c, hk, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · obtain ⟨i0, hi0⟩ : ∃ i0, ∀ k, f k ≠ some i0 := by
        by_contra hne
        exact hs (fun i => by
          by_contra hc
          exact hne ⟨i, fun k hk => hc ⟨k, hk⟩⟩)
      refine Finset.sum_involution (fun ω _ => Function.update ω i0 (!ω i0)) ?_ ?_ ?_ ?_
      · intro ω _
        have : ∏ k, c (Function.update ω i0 (!ω i0)) (f k) k = ∏ k, c ω (f k) k := by
          refine Finset.prod_congr rfl (fun k _ => ?_)
          rcases hfk : f k with _ | i
          · rfl
          · have hne : i ≠ i0 := fun h => hi0 k (hfk.trans (congrArg some h))
            simp [c, Function.update_of_ne hne]
        rw [this, CharTwo.add_self_eq_zero]
      · intro ω _ _ h
        have := congrFun h i0
        simp at this
      · intro ω _; exact Finset.mem_univ _
      · intro ω _
        funext i
        by_cases hi : i = i0
        · subst hi; simp
        · simp [Function.update_of_ne hi]
  simp_rw [h2]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun π _ => fun k => some (π k)) ?_ ?_ ?_ ?_
  · intro π _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact ⟨π.symm i, by simp⟩
  · intro π₁ _ π₂ _ h
    exact Equiv.ext fun k => Option.some_injective _ (congrFun h k)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨π, hπ⟩ := perm_of_surj f hf
    exact ⟨π, Finset.mem_univ _, funext fun k => (hπ k).symm⟩
  · intro π _; rfl

theorem eval_esymm {d n : ℕ} (y : Fin n → F) :
    MvPolynomial.eval y (MvPolynomial.esymm (Fin n) F d) =
      ∑ t ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), ∏ j ∈ t, y j := by
  simp [MvPolynomial.esymm, map_sum, map_prod]

theorem B1 {d n : ℕ} (y : Fin n → F) :
    ∑ t ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), ∏ j ∈ t, y j =
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin d → Fin n => StrictMono κ), ∏ k, y (κ k) := by
  refine Finset.sum_bij' (fun t ht => ⇑(t.orderEmbOfFin (Finset.mem_powersetCard.mp ht).2))
    (fun κ _ => Finset.univ.image κ) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (t.orderEmbOfFin _).strictMono
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hκ.injective, Finset.card_univ, Fintype.card_fin]⟩
  · intro t ht; exact Finset.image_orderEmbOfFin_univ t _
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    exact (Finset.orderEmbOfFin_unique _
      (fun x => Finset.mem_image_of_mem κ (Finset.mem_univ x)) hκ).symm
  · intro t ht
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ t (Finset.mem_powersetCard.mp ht).2]
    rw [Finset.prod_image (fun a _ b _ h => (t.orderEmbOfFin _).injective h)]

theorem B2 {d n : ℕ} (G : (Fin d → Fin n) → F) :
    ∑ κ ∈ Finset.univ.filter (fun κ : Fin d → Fin n => StrictMono κ),
      ∑ π : Equiv.Perm (Fin d), G (κ ∘ ⇑π⁻¹) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin d → Fin n => Function.Injective c), G c := by
  rw [← Finset.sum_product'
    (f := fun (κ : Fin d → Fin n) (π : Equiv.Perm (Fin d)) => G (κ ∘ ⇑π⁻¹))]
  refine Finset.sum_bij' (fun p _ => p.1 ∘ ⇑p.2⁻¹)
    (fun c _ => (c ∘ ⇑(Tuple.sort c), Tuple.sort c)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨κ, π⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp ⊢
    exact hp.injective.comp (Equiv.injective _)
  · intro c hc
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hc ⊢
    exact (Tuple.monotone_sort c).strictMono_of_injective (hc.comp (Equiv.injective _))
  · rintro ⟨κ, π⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp
    have hs : π = Tuple.sort (κ ∘ ⇑π⁻¹) := by
      rw [Tuple.eq_sort_iff]
      refine ⟨?_, ?_⟩
      · have : (κ ∘ ⇑π⁻¹) ∘ ⇑π = κ := by funext i; simp
        rw [this]; exact hp.monotone
      · intro i j hij hκ
        simp at hκ
        exact absurd (hp.injective hκ) (ne_of_lt hij)
    simp only [← hs]
    ext i
    · simp
    · rfl
  · intro c hc
    funext i; simp
  · intro p hp; rfl

theorem D2 {d n : ℕ} (x : Fin n → F) (h : Fin d → Fin n → F) :
    ∑ ω : Fin d → Bool, MvPolynomial.eval (x + ∑ i, if ω i then h i else 0)
      (MvPolynomial.esymm (Fin n) F d) = E h := by
  simp_rw [eval_esymm, B1]
  rw [Finset.sum_comm]
  have : ∀ κ : Fin d → Fin n,
      ∑ ω : Fin d → Bool, ∏ k, (x + ∑ i, if ω i then h i else 0) (κ k) =
      ∑ π : Equiv.Perm (Fin d), (fun c : Fin d → Fin n => ∏ i, h i (c i)) (κ ∘ ⇑π⁻¹) := by
    intro κ
    have e1 : ∀ ω : Fin d → Bool, ∏ k, (x + ∑ i, if ω i then h i else 0) (κ k) =
        ∏ k, (x (κ k) + ∑ i, if ω i then h i (κ k) else 0) := by
      intro ω
      refine Finset.prod_congr rfl (fun k _ => ?_)
      simp only [Pi.add_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> rfl
    simp_rw [e1]
    rw [SI (fun k => x (κ k)) (fun i k => h i (κ k))]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    exact Fintype.prod_equiv π _ _ (fun k => by simp)
  simp_rw [this]
  exact (B2 (fun c => ∏ i, h i (c i))).trans (E_eq_sum_inj h).symm

end CharTwo

theorem E_snoc {k n : ℕ} (g : Fin k → Fin n → F) (v : Fin n → F) :
    E (Fin.snoc g v : Fin (k+1) → Fin n → F) =
      ∑ a : Fin (k+1) ↪ Fin n, (∏ i : Fin k, g i (a (Fin.castSucc i))) * v (a (Fin.last k)) := by
  unfold E
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fin.prod_univ_castSucc]
  simp

theorem E_snoc_add {k n : ℕ} (g : Fin k → Fin n → F) (v w : Fin n → F) :
    E (Fin.snoc g (v + w) : Fin (k+1) → Fin n → F) =
      E (Fin.snoc g v : Fin (k+1) → Fin n → F) + E (Fin.snoc g w : Fin (k+1) → Fin n → F) := by
  simp only [E_snoc, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem E_snoc_smul {k n : ℕ} (g : Fin k → Fin n → F) (c : F) (v : Fin n → F) :
    E (Fin.snoc g (c • v) : Fin (k+1) → Fin n → F) =
      c * E (Fin.snoc g v : Fin (k+1) → Fin n → F) := by
  simp only [E_snoc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => by ring)

theorem det_eq_zero_of_cork_pos {k n : ℕ} (g : Fin k → Fin n → F) (h : 1 ≤ cork g) :
    (gram g).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hne : K g ≠ ⊥ := by
    intro hb
    unfold cork at h
    rw [hb, finrank_bot] at h
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv0, LinearMap.mem_ker.mp hv⟩

theorem vanish [CharP F 2] {k n : ℕ} (g : Fin (k+1) → Fin n → F) (hg : 2 ≤ cork g)
    (v : Fin n → F) : E (Fin.snoc g v : Fin (k+2) → Fin n → F) = 0 := by
  have h1 := cork_snoc_ge g v
  have h2 := det_eq_zero_of_cork_pos (Fin.snoc g v : Fin (k+2) → Fin n → F) (by omega)
  have h3 := E_sq (Fin.snoc g v : Fin (k+2) → Fin n → F)
  rw [h2] at h3
  exact (pow_eq_zero_iff two_ne_zero).mp h3

theorem count_Z [CharP F 2] [Fintype F] [DecidableEq F] {m n : ℕ} :
    Fintype.card F ^ (n * (m + 2)) ≤ Fintype.card F ^ 3 *
      (Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card := by
  refine le_trans count_cork (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact vanish g hg

theorem card_fun_fin [Fintype F] (n : ℕ) : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
  simp

theorem fiber_count [Fintype F] [DecidableEq F] {k n : ℕ} (g : Fin k → Fin n → F) :
    ((Finset.univ.filter (fun v => E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 0)).card : ℝ) -
      (Finset.univ.filter (fun v => E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 1)).card =
    if (∀ v, E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 0) then (Fintype.card F : ℝ) ^ n
      else 0 := by
  split_ifs with hz
  · have h0 : Finset.univ.filter (fun v => E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 0) =
        Finset.univ := Finset.filter_true_of_mem (fun v _ => hz v)
    have h1 : Finset.univ.filter (fun v => E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 1) = ∅ :=
      Finset.filter_false_of_mem (fun v _ => by rw [hz v]; exact zero_ne_one)
    rw [h0, h1, Finset.card_univ, Finset.card_empty, card_fun_fin]
    push_cast
    ring
  · obtain ⟨v1, hv1⟩ : ∃ v1, E (Fin.snoc g v1 : Fin (k+1) → Fin n → F) ≠ 0 := by
      by_contra hne
      exact hz (fun v => by by_contra hc; exact hne ⟨v, hc⟩)
    have hE0 : E (Fin.snoc g ((E (Fin.snoc g v1 : Fin (k+1) → Fin n → F))⁻¹ • v1) :
        Fin (k+1) → Fin n → F) = 1 := by
      rw [E_snoc_smul, inv_mul_cancel₀ hv1]
    have : (Finset.univ.filter (fun v => E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 0)).card =
        (Finset.univ.filter (fun v => E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 1)).card := by
      refine Finset.card_equiv
        (Equiv.addRight ((E (Fin.snoc g v1 : Fin (k+1) → Fin n → F))⁻¹ • v1)) (fun v => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
      rw [E_snoc_add, hE0]
      constructor
      · intro h; rw [h, zero_add]
      · intro h
        have h' := congrArg (· - 1) h
        simpa using h'
    rw [this, sub_self]

theorem chi_sum {ι : Type*} (χ : AddChar F ℂ) (s : Finset ι) (f : ι → F) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem star_chi [CharP F 2] (χ : AddChar F ℂ) (t : F) : star (χ t) = χ t := by
  have h : χ t * χ t = 1 := by
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> rw [h1] <;> simp

theorem fiber_char [Fintype F] [DecidableEq F] {k n : ℕ} (g : Fin k → Fin n → F) (χ : AddChar F ℂ)
    (hχ : χ ≠ 1) :
    ∑ v, χ (E (Fin.snoc g v : Fin (k+1) → Fin n → F)) =
      if (∀ v, E (Fin.snoc g v : Fin (k+1) → Fin n → F) = 0) then (Fintype.card F : ℂ) ^ n
        else 0 := by
  split_ifs with hz
  · simp only [hz, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, card_fun_fin]
    push_cast; ring
  · obtain ⟨v1, hv1⟩ : ∃ v1, E (Fin.snoc g v1 : Fin (k+1) → Fin n → F) ≠ 0 := by
      by_contra hne
      exact hz (fun v => by by_contra hc; exact hne ⟨v, hc⟩)
    obtain ⟨t0, ht0⟩ := AddChar.ne_one_iff.mp hχ
    have hE0 : E (Fin.snoc g ((t0 / E (Fin.snoc g v1 : Fin (k+1) → Fin n → F)) • v1) :
        Fin (k+1) → Fin n → F) = t0 := by
      rw [E_snoc_smul, div_mul_cancel₀ _ hv1]
    have hshift : ∑ v, χ (E (Fin.snoc g v : Fin (k+1) → Fin n → F)) =
        χ t0 * ∑ v, χ (E (Fin.snoc g v : Fin (k+1) → Fin n → F)) := by
      rw [Finset.mul_sum]
      symm
      exact Fintype.sum_equiv
        (Equiv.addRight ((t0 / E (Fin.snoc g v1 : Fin (k+1) → Fin n → F)) • v1)) _ _
        (fun v => by
          simp only [Equiv.coe_addRight]
          rw [E_snoc_add, hE0, AddChar.map_add_eq_mul, mul_comm])
    have h0 : (1 - χ t0) * ∑ v, χ (E (Fin.snoc g v : Fin (k+1) → Fin n → F)) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h).symm ht0
    · exact h

theorem eval_EM {d n : ℕ} (x : Fin d × Fin n → F) :
    MvPolynomial.eval x (elementaryMultisymmetric F d n) = E (fun i j => x (i, j)) := by
  unfold elementaryMultisymmetric E
  simp [map_sum, map_prod]

theorem card_T [Fintype F] [DecidableEq F] {d n : ℕ} (c : F) :
    (Finset.univ.filter (fun x : Fin d × Fin n → F =>
      MvPolynomial.eval x (elementaryMultisymmetric F d n) = c)).card =
    (Finset.univ.filter (fun h : Fin d → Fin n → F => E h = c)).card := by
  refine Finset.card_equiv (Equiv.curry (Fin d) (Fin n) F) (fun x => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_EM]
  rfl

theorem bias_num [Fintype F] [DecidableEq F] {m n : ℕ} :
    ((Finset.univ.filter (fun h : Fin (m+3) → Fin n → F => E h = 0)).card : ℝ) -
      (Finset.univ.filter (fun h : Fin (m+3) → Fin n → F => E h = 1)).card =
    (Fintype.card F : ℝ) ^ n * (Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card := by
  rw [card_filter_snoc (m := m+2) (fun h : Fin (m+3) → Fin n → F => E h = 0),
    card_filter_snoc (m := m+2) (fun h : Fin (m+3) → Fin n → F => E h = 1)]
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp_rw [fiber_count]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem bias_eq [Fintype F] [DecidableEq F] {m n : ℕ} :
    uniformBias (fun x : Fin (m+3) × Fin n → F =>
      MvPolynomial.eval x (elementaryMultisymmetric F (m+3) n)) =
    ((Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card : ℝ) /
      (Fintype.card F : ℝ) ^ (n * (m+2)) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : (((Finset.univ.filter (fun x : Fin (m+3) × Fin n → F =>
      MvPolynomial.eval x (elementaryMultisymmetric F (m+3) n) = 0)).card : ℝ) -
      (Finset.univ.filter (fun x : Fin (m+3) × Fin n → F =>
      MvPolynomial.eval x (elementaryMultisymmetric F (m+3) n) = 1)).card) /
      (Fintype.card (Fin (m+3) × Fin n → F) : ℝ) =
      ((Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card : ℝ) /
      (Fintype.card F : ℝ) ^ (n * (m+2)) := by
    rw [card_T, card_T, bias_num]
    have hA : (Fintype.card (Fin (m+3) × Fin n → F) : ℝ) =
        (Fintype.card F : ℝ) ^ (n * (m+2)) * (Fintype.card F : ℝ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [← pow_add]; congr 1; ring
    rw [hA, mul_comm ((Fintype.card F : ℝ) ^ n), mul_div_mul_right _ _ (pow_ne_zero _ hq)]
  unfold uniformBias
  convert key

theorem gowers_eq [CharP F 2] [Fintype F] [DecidableEq F] {m n : ℕ} (χ : AddChar F ℂ)
    (hχ : χ ≠ 1) :
    gowersCubeAverage (m+3) (fun x : Fin n → F =>
      χ (MvPolynomial.eval x (MvPolynomial.esymm (Fin n) F (m+3)))) =
    ((Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card : ℂ) /
      (Fintype.card F : ℂ) ^ (n * (m+2)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold gowersCubeAverage
  simp only [star_chi χ, ite_self]
  simp only [← chi_sum, D2]
  rw [Finset.sum_const, Finset.card_univ]
  rw [sum_snoc (m := m+2) (fun h : Fin (m+3) → Fin n → F => χ (E h))]
  simp_rw [fiber_char _ χ hχ]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_fun_fin]
  push_cast
  rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hq)) (pow_ne_zero _ hq)]
  ring

theorem rank_le (q b : ℝ) (hq : 1 < q) (hb : q ^ (-3 : ℤ) ≤ b) :
    -Real.log b / Real.log q ≤ 3 := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hb0 : 0 < q ^ (-3 : ℤ) := zpow_pos (by linarith) _
  have h1 : Real.log (q ^ (-3 : ℤ)) ≤ Real.log b := Real.log_le_log hb0 hb
  rw [Real.log_zpow] at h1
  rw [div_le_iff₀ hlogq]
  push_cast at h1
  linarith

theorem final_ineq (q Z N : ℕ) (hq : 0 < q) (h : q ^ N ≤ q ^ 3 * Z) :
    (q : ℝ) ^ (-3 : ℤ) ≤ (Z : ℝ) / (q : ℝ) ^ N := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (q : ℝ) ^ N ≤ (q : ℝ) ^ 3 * Z := by exact_mod_cast h
  rw [zpow_neg, zpow_ofNat, le_div_iff₀ (pow_pos hq' _), inv_mul_le_iff₀ (pow_pos hq' 3)]
  exact h'

end P2M_6b6d0d66

open P2M_6b6d0d66 in
theorem solution {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (n d : ℕ) (hnd : d ≤ n) (hd : 3 ≤ d) :
    analyticRank (fun x : (Fin d × Fin n) → F =>
        MvPolynomial.eval x (elementaryMultisymmetric F d n)) ≤ 3 ∧
      ∀ χ : AddChar F ℂ, χ ≠ 1 →
        (Fintype.card F : ℝ) ^ (-3 : ℤ) ≤
          gowersPower d (fun x : Fin n → F =>
            χ (MvPolynomial.eval x (MvPolynomial.esymm (Fin n) F d))) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have hcount := count_Z (F := F) (m := m) (n := n)
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hineq := final_ineq (Fintype.card F) _ (n * (m + 2)) (by omega) hcount
  refine ⟨?_, ?_⟩
  · have hpos := lt_of_lt_of_le (zpow_pos (by positivity : (0 : ℝ) < Fintype.card F) (-3 : ℤ)) hineq
    rw [analyticRank, bias_eq, if_pos hpos]
    have h3 := rank_le (Fintype.card F : ℝ) _ (by exact_mod_cast hq1) hineq
    have e3 : ((3 : ℝ) : EReal) = 3 := rfl
    rw [← e3]
    exact EReal.coe_le_coe_iff.mpr h3
  · intro χ hχ
    rw [gowersPower, gowers_eq χ hχ]
    have e : ((((Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card : ℕ) : ℂ) /
        (Fintype.card F : ℂ) ^ (n * (m+2))) =
        ((((Finset.univ.filter (fun g : Fin (m+2) → Fin n → F =>
        ∀ v, E (Fin.snoc g v : Fin (m+3) → Fin n → F) = 0)).card : ℝ) /
        (Fintype.card F : ℝ) ^ (n * (m+2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.ofReal_re]
    exact hineq
