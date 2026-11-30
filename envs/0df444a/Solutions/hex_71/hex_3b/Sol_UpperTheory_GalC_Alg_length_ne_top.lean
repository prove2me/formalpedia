-- Prove2me | solution 1 for UpperTheory.GalC.Alg.length_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:36:40.812791+00:00
-- url     : https://prove2.me/submissions/11c0def0-8d8a-4ff0-9fd0-bae3ad7dda89

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Theorems.hex_19.hex_41.Thm_UpperTheory_GalC_Alg_length_le_of_span
import Theorems.hex_90.hex_b7.Thm_UpperTheory_GalC_Alg_decomp
import Theorems.hex_d1.hex_55.Thm_UpperTheory_GalC_Alg_mem_eig
import Theorems.hex_bd.hex_3a.Thm_UpperTheory_GalC_Alg_sep_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
private theorem exists_ne_zero_smul_upL_mem_lowL (hs' : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y) (Y : Set X) :
    ∃ d : O, d ≠ 0 ∧ ∀ u ∈ upL T act Y, d • u ∈ lowL T act Y := by
  classical
  obtain ⟨g, d, hd, hg0, hdec⟩ := decomp T act hs'
  refine ⟨d, hd, fun u hu => ?_⟩
  have hkill : ∀ (W : Set X) x, x ∉ W → ∀ w ∈ ⨆ y ∈ W, heckeEig T act y,
      (act (g x)).baseChange (FractionRing O) w = 0 := by
    intro W x hx w hw
    have hle : (⨆ y ∈ W, heckeEig T act y) ≤ LinearMap.ker ((act (g x)).baseChange (FractionRing O)) := by
      refine iSup₂_le fun y hy => ?_
      intro z hz
      rw [LinearMap.mem_ker, (mem_eig T act).mp hz (g x), hg0 x y (fun h => hx (by rw [← h]; exact hy)),
        map_zero, zero_smul]
    exact hle hw
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  obtain ⟨l, hl, w, hw, hlw⟩ := Submodule.mem_sup.mp hu2
  obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hl
  rw [hdec u]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : x ∈ Y
  · have hw0 : (act (g x)).baseChange (FractionRing O) w = 0 := hkill Yᶜ x (fun h => h hx) w hw
    have hux : (act (g x)).baseChange (FractionRing O) u = (1 : FractionRing O) ⊗ₜ[O] (act (g x) m) := by
      rw [← hlw, map_add, hw0, add_zero, TensorProduct.mk_apply, LinearMap.baseChange_tmul]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [hux]
      exact LinearMap.mem_range.mpr ⟨act (g x) m, rfl⟩
    · exact (le_iSup₂ (f := fun y (_ : y ∈ Y) => heckeEig T act y) x hx) (sep_mem T act (hg0 x) u)
  · rw [hkill Y x hx u hu1]
    exact Submodule.zero_mem _
private theorem isNoetherian_upL [IsNoetherianRing O] [Module.Finite O M]
    (hs' : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y) (Y : Set X) :
    IsNoetherian O ↥(upL T act Y) := by
  obtain ⟨d, hd, hdu⟩ := exists_ne_zero_smul_upL_mem_lowL T act hs' Y
  haveI hL : IsNoetherian O ↥(inL O M) :=
    isNoetherian_of_surjective (LinearMap.rangeRestrict (TensorProduct.mk O (FractionRing O) M 1))
      (LinearMap.range_rangeRestrict _)
  let ψ : ↥(upL T act Y) →ₗ[O] ↥(inL O M) :=
    LinearMap.codRestrict (inL O M) (d • (upL T act Y).subtype) (fun u => (Submodule.mem_inf.mp (hdu u u.2)).1)
  refine isNoetherian_of_injective ψ ?_
  intro u v huv
  have h1 : d • ((u : FractionRing O ⊗[O] M) - v) = 0 := by
    have this : d • (u : FractionRing O ⊗[O] M) = d • (v : FractionRing O ⊗[O] M) := congrArg Subtype.val huv
    rw [smul_sub, this, sub_self]
  rw [← algebraMap_smul (FractionRing O), smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd ((IsFractionRing.injective O (FractionRing O)).eq_iff.mp (h1.trans (map_zero _).symm)) hd
  · exact Subtype.ext (sub_eq_zero.mp h1)
end UpperTheory.GalC.Alg
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution [IsDiscreteValuationRing O] [Module.Finite O M] (Z : Finset X) :
    Module.length O (↥(upL T act (Z : Set X)) ⧸ (lowL T act (Z : Set X)).comap (upL T act (Z : Set X)).subtype) ≠ ⊤ := by
  classical
  haveI : IsNoetherian O ↥(upL T act (Z : Set X)) := isNoetherian_upL T act hs _
  obtain ⟨d, hd, hdu⟩ := exists_ne_zero_smul_upL_mem_lowL T act hs (Z : Set X)
  obtain ⟨k, b, hb⟩ := Module.Finite.exists_fin (R := O) (M := ↥(upL T act (Z : Set X)))
  have hle := length_le_of_span b hb ((lowL T act (Z : Set X)).comap (upL T act (Z : Set X)).subtype).mkQ
    (Submodule.mkQ_surjective _) d (fun q => by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hdu q q.2)
  have hfin : Module.length O (O ⧸ Ideal.span {d}) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_quotient_span_singleton O (mem_nonZeroDivisors_of_ne_zero hd))
  exact ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.coe_ne_top k) hfin) hle
end UpperTheory.GalC.Alg
