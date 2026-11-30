-- Prove2me | solution 1 for CliffordCert.Optimal.ordinary_subspace_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:54:22.853457+00:00
-- url     : https://prove2.me/submissions/ff5f5df2-70ce-4596-af96-fc63da2c16c9

import Definitions.hex_0b.hex_91.Def_CliffordCert_Optimal_symplectic
set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal
namespace CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
def GCCov (V : Type) [AddCommGroup V] [Module F₂ V] (k L : ℕ) : Prop :=
  ∃ W : List (Submodule F₂ V), (∀ v : V, ∃ S ∈ W, v ∈ S) ∧
    (∀ S ∈ W, Module.finrank F₂ S = k) ∧ W.length ≤ L
lemma gc_finrank_map_inj {V V' : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup V']
    [Module F₂ V'] (f : V →ₗ[F₂] V') (hf : Function.Injective f) (p : Submodule F₂ V) :
    Module.finrank F₂ (p.map f) = Module.finrank F₂ p :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf p)).symm
lemma gc_cov_transport {V V' : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup V']
    [Module F₂ V'] (e : V' ≃ₗ[F₂] V) (k L : ℕ) (h : GCCov V' k L) : GCCov V k L := by
  obtain ⟨W, h1, h2, h3⟩ := h
  refine ⟨W.map (fun S => S.map e.toLinearMap), ?_, ?_, by simpa using h3⟩
  · intro v
    obtain ⟨S, hS, hv⟩ := h1 (e.symm v)
    exact ⟨S.map e.toLinearMap, List.mem_map.mpr ⟨S, hS, rfl⟩, ⟨e.symm v, hv, by simp⟩⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    rw [LinearEquiv.finrank_map_eq]; exact h2 T hT
lemma gc_list_univ_length (K : Type) [Fintype K] :
    (Finset.univ : Finset K).toList.length = Fintype.card K := by
  simp
lemma gc_gf_card (t : ℕ) (ht : t ≠ 0) [Fintype (GaloisField 2 t)] :
    Fintype.card (GaloisField 2 t) = 2 ^ t := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 t ht
lemma gc_gf_finrank (t : ℕ) (ht : t ≠ 0) : Module.finrank F₂ (GaloisField 2 t) = t :=
  GaloisField.finrank 2 ht
lemma gc_caseA (t k : ℕ) (ht : 1 ≤ t) (htk : t < k) :
    GCCov ((GaloisField 2 t × GaloisField 2 t) × Binary (k - t)) k (2 * 2 ^ t) := by
  set K := GaloisField 2 t
  letI : Fintype K := Fintype.ofFinite K
  have hK : Module.finrank F₂ K = t := gc_gf_finrank t (by omega)
  let f : Option K → (K →ₗ[F₂] K × K) := fun b => match b with
    | none => LinearMap.inr F₂ K K
    | some c => (LinearMap.id : K →ₗ[F₂] K).prod (LinearMap.mulLeft F₂ c)
  have finj : ∀ b, Function.Injective (f b) := by
    intro b; cases b with
    | none => exact LinearMap.inr_injective
    | some c => intro x y h; simpa [f] using congrArg Prod.fst h
  let S : Option K → Submodule F₂ ((K × K) × Binary (k - t)) := fun b =>
    LinearMap.range ((f b).prodMap (LinearMap.id : Binary (k - t) →ₗ[F₂] Binary (k - t)))
  refine ⟨(Finset.univ : Finset (Option K)).toList.map S, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, w⟩
    by_cases hx : x = 0
    · refine ⟨S none, List.mem_map.mpr ⟨none, by simp, rfl⟩, ⟨(y, w), ?_⟩⟩
      simp [f, hx]
    · refine ⟨S (some (y / x)), List.mem_map.mpr ⟨some (y / x), by simp, rfl⟩, ⟨(x, w), ?_⟩⟩
      show ((x, y / x * x), w) = ((x, y), w)
      rw [div_mul_cancel₀ y hx]
  · intro T hT
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hT
    rw [LinearMap.finrank_range_of_inj]
    · rw [Module.finrank_prod, hK, Module.finrank_fin_fun]; omega
    · intro p q h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [LinearMap.prodMap_apply, LinearMap.id_coe, id_eq] at h1 h2
      exact Prod.ext (finj b h1) h2
  · simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_option]
    rw [gc_gf_card t (by omega)]
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
lemma gc_caseB (t k : ℕ) (hk : 1 ≤ k) (hkt : k ≤ t) (L : ℕ)
    (hrec : GCCov (GaloisField 2 t) k L) :
    GCCov (Binary k × GaloisField 2 t) k (2 ^ t + L) := by
  set K := GaloisField 2 t
  letI : Fintype K := Fintype.ofFinite K
  have hK : Module.finrank F₂ K = t := gc_gf_finrank t (by omega)
  have hdim : Module.finrank F₂ K = Module.finrank F₂ (Binary k × Binary (t - k)) := by
    rw [hK, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; omega
  let e2 : K ≃ₗ[F₂] Binary k × Binary (t - k) := LinearEquiv.ofFinrankEq _ _ hdim
  let ι : Binary k →ₗ[F₂] K := e2.symm.toLinearMap ∘ₗ LinearMap.inl F₂ _ _
  have hι : Function.Injective ι := e2.symm.injective.comp LinearMap.inl_injective
  let g : K → (Binary k →ₗ[F₂] Binary k × K) := fun c =>
    (LinearMap.id : Binary k →ₗ[F₂] Binary k).prod (LinearMap.mulLeft F₂ c ∘ₗ ι)
  let G : K → Submodule F₂ (Binary k × K) := fun c => LinearMap.range (g c)
  obtain ⟨M, hM1, hM2, hM3⟩ := hrec
  refine ⟨(Finset.univ : Finset K).toList.map G ++
      M.map (fun S => S.map (LinearMap.inr F₂ (Binary k) K)), ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    by_cases hx : x = 0
    · obtain ⟨S, hS, hy⟩ := hM1 y
      refine ⟨S.map (LinearMap.inr F₂ (Binary k) K),
        List.mem_append_right _ (List.mem_map.mpr ⟨S, hS, rfl⟩), ⟨y, hy, ?_⟩⟩
      simp [hx]
    · have hιx : ι x ≠ 0 := by
        intro h; apply hx; apply hι; rw [h, map_zero]
      refine ⟨G (y / ι x), List.mem_append_left _ (List.mem_map.mpr ⟨y / ι x, by simp, rfl⟩),
        ⟨x, ?_⟩⟩
      show (x, y / ι x * ι x) = (x, y)
      rw [div_mul_cancel₀ y hιx]
  · intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hT
      rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
      intro p q h; simpa [g] using congrArg Prod.fst h
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
      rw [gc_finrank_map_inj _ LinearMap.inr_injective]; exact hM2 S hS
  · simp only [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ]
    rw [gc_gf_card t (by omega)]; omega
lemma gc_ord_aux (m : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V],
    Module.finrank F₂ V = m → ∀ k, 1 ≤ k → k ≤ m → GCCov V k (2 * 2 ^ (m - k)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V _ _ _ hV k hk hkm
  by_cases h0 : m - k = 0
  · refine ⟨[⊤], fun v => ⟨⊤, by simp, Submodule.mem_top⟩, ?_, by simp; have := Nat.two_pow_pos (m - k); omega⟩
    intro S hS
    rw [List.mem_singleton.mp hS, finrank_top]; omega
  set t := m - k with ht
  by_cases htk : t < k
  · have hdim : Module.finrank F₂ ((GaloisField 2 t × GaloisField 2 t) × Binary (k - t)) =
        Module.finrank F₂ V := by
      rw [Module.finrank_prod, Module.finrank_prod, gc_gf_finrank t h0, Module.finrank_fin_fun, hV]
      omega
    exact gc_cov_transport (LinearEquiv.ofFinrankEq _ _ hdim) k _ (gc_caseA t k (by omega) htk)
  · push Not at htk
    have hrec := ih t (by omega) (GaloisField 2 t) (gc_gf_finrank t h0) k hk htk
    have hdim : Module.finrank F₂ (Binary k × GaloisField 2 t) = Module.finrank F₂ V := by
      rw [Module.finrank_prod, gc_gf_finrank t h0, Module.finrank_fin_fun, hV]; omega
    have h := gc_cov_transport (LinearEquiv.ofFinrankEq _ _ hdim) k _ (gc_caseB t k hk htk _ hrec)
    obtain ⟨W, h1, h2, h3⟩ := h
    refine ⟨W, h1, h2, h3.trans ?_⟩
    have : 2 * 2 ^ (t - k) ≤ 2 ^ t := by
      calc 2 * 2 ^ (t - k) = 2 ^ (t - k + 1) := by ring
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
theorem gc_ordinary_subspace_cover (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∃ W : List (Submodule F₂ (Binary N)),
      IsKCover k W ∧ W.length ≤ 2 * 2^(N-k) := by
  obtain ⟨W, h1, h2, h3⟩ := gc_ord_aux N (Binary N) (Module.finrank_fin_fun F₂) k hk hkN
  exact ⟨W, ⟨fun v _ => h1 v, h2⟩, h3⟩
end CliffordCert.Optimal
open CliffordCert.Optimal in
theorem solution (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∃ W : List (Submodule F₂ (Binary N)),
      IsKCover k W ∧ W.length ≤ 2 * 2^(N-k) :=
  gc_ordinary_subspace_cover N k hk hkN
