-- Prove2me | solution 1 for CliffordCert.Optimal.UB.label_symplectic_basis_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:46:07.927545+00:00
-- url     : https://prove2.me/submissions/2a15cdef-ca23-4f59-ba62-ad70f40bc9ee

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace CRAux
open CliffordCert.Optimal
variable {n : ℕ}
lemma comm_add_left (v v' w : Label n) :
    commutation (v + v') w = commutation v w + commutation v' w := by
  unfold commutation
  rw [← Finset.sum_add_distrib]; congr 1; ext j
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
lemma comm_smul_left (c : F₂) (v w : Label n) :
    commutation (c • v) w = c * commutation v w := by
  unfold commutation
  rw [Finset.mul_sum]; congr 1; ext j
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
lemma comm_symm (v w : Label n) : commutation v w = commutation w v := by
  unfold commutation; congr 1; ext j; ring
lemma two_eq_zero_F2 : (2 : F₂) = 0 := rfl
lemma comm_self (v : Label n) : commutation v v = 0 := by
  unfold commutation
  apply Finset.sum_eq_zero; intro j _
  have : v.1 j * v.2 j + v.2 j * v.1 j = 2 * (v.1 j * v.2 j) := by ring
  rw [this, two_eq_zero_F2, zero_mul]
lemma comm_zero_left (w : Label n) : commutation 0 w = 0 := by
  unfold commutation; simp
def commL (w : Label n) : Label n →ₗ[F₂] F₂ where
  toFun v := commutation v w
  map_add' v v' := comm_add_left v v' w
  map_smul' c v := by simp [comm_smul_left]
lemma commL_apply (w v : Label n) : commL w v = commutation v w := rfl
lemma comm_sum_left {ι : Type} (s : Finset ι) (g : ι → Label n) (w : Label n) :
    commutation (∑ i ∈ s, g i) w = ∑ i ∈ s, commutation (g i) w := by
  exact map_sum (commL w) g s
lemma comm_add_right (v w w' : Label n) :
    commutation v (w + w') = commutation v w + commutation v w' := by
  rw [comm_symm, comm_add_left, comm_symm w, comm_symm w']
lemma comm_smul_right (c : F₂) (v w : Label n) :
    commutation v (c • w) = c * commutation v w := by
  rw [comm_symm, comm_smul_left, comm_symm]
lemma F2_ne_zero_eq_one : ∀ x : F₂, x ≠ 0 → x = 1 := by decide
def Pairs (k : ℕ) (e f : Fin n → Label n) : Prop :=
  ∀ i j : Fin n, i.val < k → j.val < k →
    commutation (e i) (f j) = (if i = j then 1 else 0) ∧
    commutation (e i) (e j) = 0 ∧ commutation (f i) (f j) = 0
lemma step (W : Submodule F₂ (Label n)) (hW : LabelNondegenerate W) (k : ℕ) (hk : k ≤ n)
    (e f : Fin n → Label n) (hmem : ∀ i : Fin n, i.val < k → e i ∈ W ∧ f i ∈ W)
    (hpair : Pairs k e f) (hdim : 2 * k < Module.finrank F₂ W) :
    ∃ x ∈ W, ∃ y ∈ W, commutation x y = 1 ∧ ∀ i : Fin n, i.val < k →
      commutation x (e i) = 0 ∧ commutation x (f i) = 0 ∧
      commutation y (e i) = 0 ∧ commutation y (f i) = 0 := by
  let ι : Fin k → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.2 hk⟩
  let φ : W →ₗ[F₂] (Fin k → F₂) × (Fin k → F₂) :=
    LinearMap.prod (LinearMap.pi fun i => (commL (e (ι i))) ∘ₗ W.subtype)
      (LinearMap.pi fun i => (commL (f (ι i))) ∘ₗ W.subtype)
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hxe : ∀ i : Fin n, i.val < k → commutation (x : Label n) (e i) = 0 ∧
      commutation (x : Label n) (f i) = 0 := by
    intro i hi
    have h := LinearMap.mem_ker.mp hx
    have h1 := congrArg (fun p => p.1 ⟨i.val, hi⟩) h
    have h2 := congrArg (fun p => p.2 ⟨i.val, hi⟩) h
    simp [φ, commL_apply, ι] at h1 h2
    exact ⟨h1, h2⟩
  have hxne : (x : Label n) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨w, hwW, hxw⟩ : ∃ w ∈ W, commutation (x : Label n) w = 1 := by
    by_contra hcon
    push Not at hcon
    apply hxne
    apply hW _ x.2
    intro w hw
    by_contra h'
    exact hcon w hw (F2_ne_zero_eq_one _ h')
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  let y : Label n := w + ∑ i ∈ s, (commutation w (f i) • e i + commutation w (e i) • f i)
  have hyW : y ∈ W := by
    apply W.add_mem hwW
    apply W.sum_mem; intro i hi
    have hi' : i.val < k := (Finset.mem_filter.mp hi).2
    exact W.add_mem (W.smul_mem _ (hmem i hi').1) (W.smul_mem _ (hmem i hi').2)
  have hy_expand : ∀ z : Label n, commutation y z = commutation w z +
      ∑ i ∈ s, (commutation w (f i) * commutation (e i) z +
        commutation w (e i) * commutation (f i) z) := by
    intro z
    simp only [y, comm_add_left, comm_sum_left, comm_smul_left]
  refine ⟨x, x.2, y, hyW, ?_, ?_⟩
  · rw [comm_symm, hy_expand, comm_symm w, hxw]
    have : ∑ i ∈ s, (commutation w (f i) * commutation (e i) x +
        commutation w (e i) * commutation (f i) x) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hi' : i.val < k := (Finset.mem_filter.mp hi).2
      rw [comm_symm (e i), comm_symm (f i), (hxe i hi').1, (hxe i hi').2]; ring
    rw [this, add_zero]
  · intro j hj
    refine ⟨(hxe j hj).1, (hxe j hj).2, ?_, ?_⟩
    · rw [hy_expand]
      rw [Finset.sum_eq_single j]
      · have h := hpair j j hj hj
        rw [h.2.1, comm_symm (f j), h.1, if_pos rfl]
        have : commutation w (e j) + (commutation w (f j) * 0 + commutation w (e j) * 1)
          = 2 * commutation w (e j) := by ring
        rw [this, two_eq_zero_F2, zero_mul]
      · intro i hi hij
        have hi' : i.val < k := (Finset.mem_filter.mp hi).2
        have h := hpair i j hi' hj
        have h2 := hpair j i hj hi'
        rw [h.2.1, comm_symm (f i), h2.1, if_neg (Ne.symm hij)]; ring
      · intro hj'; exact absurd (show j ∈ s from Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj'
    · rw [hy_expand]
      rw [Finset.sum_eq_single j]
      · have h := hpair j j hj hj
        rw [h.2.2, h.1, if_pos rfl]
        have : commutation w (f j) + (commutation w (f j) * 1 + commutation w (e j) * 0)
          = 2 * commutation w (f j) := by ring
        rw [this, two_eq_zero_F2, zero_mul]
      · intro i hi hij
        have hi' : i.val < k := (Finset.mem_filter.mp hi).2
        have h := hpair i j hi' hj
        have h2 := hpair i j hi' hj
        rw [h.1, if_neg hij, h2.2.2]; ring
      · intro hj'; exact absurd (show j ∈ s from Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj'
lemma pairs_update (k : ℕ) (hk : k < n) (e f : Fin n → Label n) (hp : Pairs k e f)
    (x y : Label n) (hxy : commutation x y = 1)
    (horth : ∀ i : Fin n, i.val < k →
      commutation x (e i) = 0 ∧ commutation x (f i) = 0 ∧
      commutation y (e i) = 0 ∧ commutation y (f i) = 0) :
    Pairs (k + 1) (Function.update e ⟨k, hk⟩ x) (Function.update f ⟨k, hk⟩ y) := by
  intro i j hi hj
  have key : ∀ i : Fin n, i.val < k + 1 → i = ⟨k, hk⟩ ∨ i.val < k := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  rcases key i hi with rfl | hi' <;> rcases key j hj with rfl | hj'
  · simp [hxy, comm_self]
  · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => by rw [← h] at hj'; simp at hj'
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hne), if_neg hne]
    exact ⟨(horth j hj').2.1, (horth j hj').1, (horth j hj').2.2.2⟩
  · have hne : i ≠ (⟨k, hk⟩ : Fin n) := fun h => by rw [h] at hi'; simp at hi'
    simp only [Function.update_self, Function.update_of_ne hne, if_neg hne]
    refine ⟨?_, ?_, ?_⟩
    · rw [comm_symm]; exact (horth i hi').2.2.1
    · rw [comm_symm]; exact (horth i hi').1
    · rw [comm_symm]; exact (horth i hi').2.2.2
  · have hne1 : i ≠ (⟨k, hk⟩ : Fin n) := fun h => by rw [h] at hi'; simp at hi'
    have hne2 : j ≠ (⟨k, hk⟩ : Fin n) := fun h => by rw [h] at hj'; simp at hj'
    simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact hp i j hi' hj'
lemma extend (W : Submodule F₂ (Label n)) (hW : LabelNondegenerate W) (h : ℕ)
    (hdim : Module.finrank F₂ W = 2 * h) (hh : h ≤ n) (k0 : ℕ) (e0 f0 : Fin n → Label n)
    (hmem0 : ∀ i : Fin n, i.val < k0 → e0 i ∈ W ∧ f0 i ∈ W) (hp0 : Pairs k0 e0 f0) :
    ∀ k, k0 ≤ k → k ≤ h → ∃ e f : Fin n → Label n, Pairs k e f ∧
      (∀ i : Fin n, i.val < k → e i ∈ W ∧ f i ∈ W) ∧
      ∀ i : Fin n, i.val < k0 → e i = e0 i ∧ f i = f0 i := by
  intro k hk0
  induction k, hk0 using Nat.le_induction with
  | base => intro _; exact ⟨e0, f0, hp0, hmem0, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ k hk0k ih =>
    intro hkh
    obtain ⟨e, f, hp, hmem, hagree⟩ := ih (by omega)
    obtain ⟨x, hxW, y, hyW, hxy, horth⟩ :=
      step W hW k (by omega) e f hmem hp (by omega)
    have hkn : k < n := by omega
    refine ⟨Function.update e ⟨k, hkn⟩ x, Function.update f ⟨k, hkn⟩ y,
      pairs_update k hkn e f hp x y hxy horth, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = ⟨k, hkn⟩
      · subst hik; simp [hxW, hyW]
      · have : i.val < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
          · exact h'
          · exact absurd (Fin.ext h') hik
        simp only [Function.update_of_ne hik]; exact hmem i this
    · intro i hi
      have hik : i ≠ ⟨k, hkn⟩ := fun h' => by rw [h'] at hi; simp at hi; omega
      simp only [Function.update_of_ne hik]; exact hagree i hi
lemma top_nondeg : LabelNondegenerate (⊤ : Submodule F₂ (Label n)) := by
  intro v _ hv
  have h1 : ∀ j, v.1 j = 0 := by
    intro j
    have := hv ((0 : Binary n), Pi.single j 1) trivial
    unfold commutation at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb; simp [hb]
    · simp
  have h2 : ∀ j, v.2 j = 0 := by
    intro j
    have := hv (Pi.single j 1, (0 : Binary n)) trivial
    unfold commutation at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb; simp [hb]
    · simp
  ext j
  · exact h1 j
  · exact h2 j
lemma finrank_label : Module.finrank F₂ (Label n) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]; ring
def frameMap {q : ℕ} (hqn : q ≤ n) (e f : Fin n → Label n) :
    (Fin q → F₂) × (Fin q → F₂) →ₗ[F₂] Label n where
  toFun p := ∑ i, (p.1 i • e (Fin.castLE hqn i) + p.2 i • f (Fin.castLE hqn i))
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by abel)
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_add, RingHom.id_apply]
lemma frameMap_injective {q : ℕ} (hqn : q ≤ n) (e f : Fin n → Label n)
    (hp : Pairs q e f) : Function.Injective (frameMap hqn e f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp0
  have hz : ∀ z : Label n, commutation (frameMap hqn e f p) z =
      ∑ i, (p.1 i * commutation (e (Fin.castLE hqn i)) z +
        p.2 i * commutation (f (Fin.castLE hqn i)) z) := by
    intro z
    simp only [frameMap, LinearMap.coe_mk, AddHom.coe_mk, comm_sum_left, comm_add_left,
      comm_smul_left]
  rw [hp0] at hz
  ext j
  · have h := hz (f (Fin.castLE hqn j))
    rw [comm_zero_left, Finset.sum_eq_single j] at h
    · have hjj := hp (Fin.castLE hqn j) (Fin.castLE hqn j) j.2 j.2
      rw [hjj.1, if_pos rfl, comm_symm, hjj.2.2] at h
      simpa using h.symm
    · intro i _ hij
      have hne : Fin.castLE hqn i ≠ Fin.castLE hqn j := fun h' => hij (Fin.castLE_injective _ h')
      have h1 := hp (Fin.castLE hqn i) (Fin.castLE hqn j) i.2 j.2
      rw [h1.1, if_neg hne, h1.2.2]; ring
    · simp
  · have h := hz (e (Fin.castLE hqn j))
    rw [comm_zero_left, Finset.sum_eq_single j] at h
    · have hjj := hp (Fin.castLE hqn j) (Fin.castLE hqn j) j.2 j.2
      rw [hjj.2.1, comm_symm, hjj.1, if_pos rfl] at h
      simpa using h.symm
    · intro i _ hij
      have hne : Fin.castLE hqn j ≠ Fin.castLE hqn i := fun h' =>
        hij (Fin.castLE_injective _ h'.symm)
      have h1 := hp (Fin.castLE hqn i) (Fin.castLE hqn j) i.2 j.2
      have h2 := hp (Fin.castLE hqn j) (Fin.castLE hqn i) j.2 i.2
      rw [h1.2.1, comm_symm, h2.1, if_neg hne]; ring
    · simp
lemma sum_castLE {q : ℕ} (hqn : q ≤ n) (G : Fin n → Label n)
    (hG : ∀ i : Fin n, q ≤ i.val → G i = 0) :
    ∑ i : Fin n, G i = ∑ i : Fin q, G (Fin.castLE hqn i) := by
  have hm : ∑ i : Fin q, G (Fin.castLE hqn i) =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hqn), G i := by rw [Finset.sum_map]; rfl
  rw [hm]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hG
  by_contra hlt
  push Not at hlt
  exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
end CRAux
open CliffordCert.Optimal CRAux in
theorem solution {n q : ℕ} (hqn : q ≤ n)
    (S : Submodule F₂ (Label n)) (hS : LabelNondegenerate S)
    (hdim : Module.finrank F₂ S = 2 * q) :
    ∃ e f : Fin n → Label n,
      (∀ i j, commutation (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, commutation (e i) (e j) = 0) ∧
      (∀ i j, commutation (f i) (f j) = 0) ∧
      ∀ v : Label n, v ∈ S ↔ ∃ a b : Fin n → F₂,
        (∀ i : Fin n, q ≤ i.val → a i = 0 ∧ b i = 0) ∧
        v = ∑ i, (a i • e i + b i • f i) := by
  obtain ⟨e1, f1, hp1, hmem1, -⟩ := extend S hS q hdim hqn 0 0 0
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i j hi => absurd hi (Nat.not_lt_zero _))
    q (Nat.zero_le _) le_rfl
  obtain ⟨e, f, hp, -, hagree⟩ := extend (⊤ : Submodule F₂ (Label n)) top_nondeg n
    (by rw [finrank_top, finrank_label]) le_rfl q e1 f1
    (fun i _ => ⟨trivial, trivial⟩) hp1 n hqn le_rfl
  have hmemS : ∀ i : Fin n, i.val < q → e i ∈ S ∧ f i ∈ S := by
    intro i hi; rw [(hagree i hi).1, (hagree i hi).2]; exact hmem1 i hi
  have hpq : Pairs q e f := fun i j hi hj => hp i j (by omega) (by omega)
  refine ⟨e, f, fun i j => (hp i j i.2 j.2).1, fun i j => (hp i j i.2 j.2).2.1,
    fun i j => (hp i j i.2 j.2).2.2, ?_⟩
  intro v
  constructor
  · intro hv
    have hrange : LinearMap.range (frameMap hqn e f) = S := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨p, rfl⟩
        simp only [frameMap, LinearMap.coe_mk, AddHom.coe_mk]
        apply S.sum_mem; intro i _
        exact S.add_mem (S.smul_mem _ (hmemS _ i.2).1) (S.smul_mem _ (hmemS _ i.2).2)
      · rw [LinearMap.finrank_range_of_inj (frameMap_injective hqn e f hpq), hdim,
          Module.finrank_prod, Module.finrank_fin_fun]; ring
    rw [← hrange] at hv
    obtain ⟨p, rfl⟩ := hv
    refine ⟨fun i => if h : i.val < q then p.1 ⟨i.val, h⟩ else 0,
      fun i => if h : i.val < q then p.2 ⟨i.val, h⟩ else 0, ?_, ?_⟩
    · intro i hi; simp [show ¬ i.val < q by omega]
    · rw [sum_castLE hqn]
      · simp only [frameMap, LinearMap.coe_mk, AddHom.coe_mk]
        apply Finset.sum_congr rfl; intro i _
        simp [i.2]
      · intro i hi; simp [show ¬ i.val < q by omega]
  · rintro ⟨a, b, hab, rfl⟩
    apply S.sum_mem; intro i _
    by_cases hi : i.val < q
    · exact S.add_mem (S.smul_mem _ (hmemS i hi).1) (S.smul_mem _ (hmemS i hi).2)
    · rw [(hab i (by omega)).1, (hab i (by omega)).2]; simp
