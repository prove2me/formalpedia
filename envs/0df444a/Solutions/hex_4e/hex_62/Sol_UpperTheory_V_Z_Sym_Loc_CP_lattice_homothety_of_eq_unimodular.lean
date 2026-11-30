-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.lattice_homothety_of_eq_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:49.352366+00:00
-- url     : https://prove2.me/submissions/4f71661c-3c57-49cb-9983-bc8128488d6d

import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Theorems.hex_6d.hex_7d.Thm_UpperTheory_V_Z_Sym_Loc_CP_coord
import Theorems.hex_64.hex_c8.Thm_UpperTheory_V_Z_Sym_Loc_CP_exists_efh
import Theorems.hex_1f.hex_bc.Thm_UpperTheory_V_Z_Sym_Loc_CP_lat_basis
import Theorems.hex_72.hex_49.Thm_UpperTheory_V_Z_Sym_Loc_CP_mem_S0_of_sum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
  {c t s : K} {ε : Oˣ} {β : Etau K τ}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hD : τ ^ 2 - 4 ≠ 0) (hs : s ≠ 0) (hu : IsUnit β) {Λ Λ' : Set (Etau K τ)} (hΛ : IsLat O τ Λ) (hΛ' : IsLat O τ Λ')
    (hS : S0 s β Λ = S0 s β Λ') : ∃ k : Kˣ, Λ' = ((k : K) • ·) '' Λ := by
  obtain ⟨y₁, y₂, hy, hb⟩ := lat_basis L hD hΛ
  have h2 : (2 : K) ≠ 0 := by
    have := (L.two.map (algebraMap O K)).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨e, f, h, he1, he2, hf1, hf2, -, -⟩ := exists_efh hD h2 hs hu hy
  have hy1 : y₁ ≠ 0 := by
    rintro rfl
    simp at hy
  have h0 : (0 : Etau K τ) ∈ Λ := (hb 0).mpr ⟨0, 0, by simp⟩
  have hy1m : y₁ ∈ Λ := (hb _).mpr ⟨1, 0, by simp⟩
  have hy2m : y₂ ∈ Λ := (hb _).mpr ⟨0, 1, by simp⟩
  have heS : e ∈ S0 s β Λ := (mem_S0_of_sum_eq hb).mpr ⟨by rw [he1]; exact h0, by rw [he2]; exact hy1m⟩
  have hfS : f ∈ S0 s β Λ := (mem_S0_of_sum_eq hb).mpr ⟨by rw [hf1]; exact hy2m, by rw [hf2]; exact h0⟩
  rw [hS] at heS hfS
  obtain ⟨u, hu'⟩ := hΛ'.fg
  have hspan := hΛ'.span
  subst hu'
  set M' : Submodule O (Etau K τ) := Submodule.span O (u : Set (Etau K τ)) with hM'
  set g : K →ₗ[O] Etau K τ := (LinearMap.toSpanSingleton K (Etau K τ) y₁).restrictScalars O with hg
  have hgp : ∀ p, g p = p • y₁ := fun p => rfl
  set J : Submodule O K := M'.comap g with hJ
  have hmemJ : ∀ p, p ∈ J ↔ p • y₁ ∈ M' := fun p => by rw [hJ, Submodule.mem_comap, hgp]
  have hginj : Function.Injective g := by
    intro p q hpq
    rw [hgp, hgp] at hpq
    exact smul_left_injective K hy1 hpq
  have hJfg : J.FG := Submodule.fg_of_fg_map_injective g hginj
    (Submodule.FG.of_le (Submodule.fg_span (Finset.finite_toSet u)) (Submodule.map_comap_le g M'))
  haveI := L.frac
  obtain ⟨k, hk⟩ := (FractionalIdeal.isPrincipal
    (⟨J, FractionalIdeal.isFractional_of_fg hJfg⟩ : FractionalIdeal (nonZeroDivisors O) K)).principal
  change J = Submodule.span O {k} at hk
  have hcoef : ∀ b ∈ M', ∀ p q : K, b = p • y₁ + q • y₂ → p ∈ J ∧ q ∈ J := by
    intro b hbM p q hbpq
    have hE : ∀ y ∈ M', psi s β e y ∈ M' := heS
    have hF : ∀ y ∈ M', psi s β f y ∈ M' := hfS
    have h1 := hE _ (hF _ hbM)
    have h2' := hE _ hbM
    rw [hbpq] at h1 h2'
    simp only [map_add, map_smul, he1, he2, hf1, hf2, smul_zero, add_zero, zero_add] at h1 h2'
    exact ⟨(hmemJ p).mpr h1, (hmemJ q).mpr h2'⟩
  have hback : ∀ p q : K, p ∈ J → q ∈ J → p • y₁ + q • y₂ ∈ M' := by
    intro p q hp hq
    have hF : ∀ y ∈ M', psi s β f y ∈ M' := hfS
    have := hF _ ((hmemJ q).mp hq)
    simp only [map_smul, hf1] at this
    exact M'.add_mem ((hmemJ p).mp hp) this
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hsub : (M' : Set (Etau K τ)) ⊆ {0} := by
      intro b hbM
      have hc := coord hy b
      obtain ⟨hp, hq⟩ := hcoef b hbM _ _ hc
      rw [hk, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hp hq
      rw [hc, hp, hq]
      simp
    have : Submodule.span K (M' : Set (Etau K τ)) ≤ ⊥ := by
      rw [Submodule.span_le]
      simpa using hsub
    rw [hspan, le_bot_iff] at this
    exact hy1 (by simpa [this] using (Submodule.mem_top : y₁ ∈ (⊤ : Submodule K (Etau K τ))))
  refine ⟨Units.mk0 k hk0, ?_⟩
  ext b
  simp only [Units.val_mk0, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hbM
    have hc := coord hy b
    obtain ⟨hp, hq⟩ := hcoef b hbM _ _ hc
    rw [hk, Submodule.mem_span_singleton] at hp hq
    obtain ⟨a, ha⟩ := hp
    obtain ⟨a', ha'⟩ := hq
    refine ⟨algebraMap O K a • y₁ + algebraMap O K a' • y₂, (hb _).mpr ⟨a, a', rfl⟩, ?_⟩
    rw [hc, ← ha, ← ha', smul_add, smul_smul, smul_smul, Algebra.smul_def a k, Algebra.smul_def a' k,
      mul_comm k, mul_comm k]
  · rintro ⟨y, hyΛ, rfl⟩
    obtain ⟨p, q, rfl⟩ := (hb y).mp hyΛ
    rw [smul_add, smul_smul, smul_smul]
    apply hback
    · rw [hk, Submodule.mem_span_singleton]
      exact ⟨p, by rw [Algebra.smul_def, mul_comm]⟩
    · rw [hk, Submodule.mem_span_singleton]
      exact ⟨q, by rw [Algebra.smul_def, mul_comm]⟩
end UpperTheory.V.Z.Sym.Loc.CP
