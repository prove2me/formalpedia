-- Prove2me | solution 1 for GlobalTheory.NormSum.AdLattice.lat_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:06:16.716124+00:00
-- url     : https://prove2.me/submissions/22244f4a-25d4-4f4c-9d8a-455448105c24

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_1c.hex_da.Thm_GlobalTheory_NormSum_AdLattice_lat_span
import Theorems.hex_dc.hex_32.Thm_GlobalTheory_NormSum_AdLattice_incl_mem_iff
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_NormSum_AdLattice_map_one_incl
import Theorems.hex_48.hex_48.Thm_GlobalTheory_NormSum_AdLattice_hform_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_95.hex_cf.Thm_Formalism_UG_P_csDual_hform_incl
import Theorems.hex_2d.hex_d5.Thm_Formalism_UG_P_csDual_sig_mem
import Theorems.hex_d8.hex_c4.Thm_Formalism_UG_P_csDual_span
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_40.hex_9d.Thm_Formalism_UG_P_sf_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.AdLattice
theorem _root_.solution (σ : E →ₐ[F] E) (g : GL n 𝒜)
    (hg : g ∈ UPts σ (1 : Matrix n n E) (FiniteAdeleRing (𝓞 F) F)) (y : n → E) :
    y ∈ lat g ↔ ∀ x ∈ lat g, ∑ i, σ (x i) * y i ∈ (algebraMap (𝓞 E) E).range := by
  have hU : cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) (g : Matrix n n 𝒜) * (1 : Matrix n n E).map ι *
      (g : Matrix n n 𝒜) = (1 : Matrix n n E).map ι := hg
  have hback : ∀ v : n → 𝒜, (g : Matrix n n 𝒜) *ᵥ (((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ v) = v := by
    intro v; rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  constructor
  · intro hy x hx
    rw [mem_lat] at hx hy
    have h1 := csDual_hform_incl σ (1 : Matrix n n E) x y
    rw [← hback (fun i => ι (x i)), ← hback (fun i => ι (y i)), hform_mulVec, hU, map_one_incl,
      hform_one, hform_one] at h1
    rw [← incl_mem_iff (F := F)]
    have h2 : ι (∑ i, σ (x i) * y i) = _ := h1.symm
    rw [h2]
    exact sum_mem fun i _ => mul_mem (csDual_sig_mem σ (hx i)) (hy i)
  · intro hy
    rw [mem_lat]
    intro j
    have h1 := (lat_span g ((g : Matrix n n 𝒜) *ᵥ Pi.single j 1)).2 (by
      intro k
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _)
    have h2 := csDual_span σ (1 : Matrix n n E) (lat g) y
      (fun x hx => by rw [hform_one]; exact hy x hx) _ h1
    rwa [← hback (fun i => ι (y i)), hform_mulVec, hU, map_one_incl, sf_single, one_mulVec] at h2
end GlobalTheory.NormSum.AdLattice
