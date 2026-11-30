-- Prove2me | solution 1 for GlobalTheory.PointLattice.globLat_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:50:30.381641+00:00
-- url     : https://prove2.me/submissions/b5a7bd98-8ffc-45a4-ab55-cc19d955b9d4

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Theorems.hex_a9.hex_48.Thm_GlobalTheory_PointLattice_mem_range_of_incl
import Theorems.hex_68.hex_df.Thm_GlobalTheory_PointLattice_integral_of_selfDual
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_PointLattice_mem_latS_of_integral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_4d.Thm_Formalism_UG_P_adelstab_mem_iff
import Theorems.hex_d8.hex_c4.Thm_Formalism_UG_P_csDual_span
import Theorems.hex_93.hex_4e.Thm_Formalism_UG_P_csGlob_eq
import Theorems.hex_4d.hex_ea.Thm_Formalism_UG_P_csGlob_intAdApprox
import Theorems.hex_eb.hex_36.Thm_Formalism_UG_P_csScale_glob
import Theorems.hex_2f.hex_ea.Thm_Formalism_UG_P_csSpan_back
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointLattice
open Formalism.UG Formalism.UG.P IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable (σ : E →ₐ[F] E) (J : Matrix n n E) (Λ : Submodule (𝓞 E) (n → E))
  (hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, hform (σ : E →+* E) J y x ∈ (algebraMap (𝓞 E) E).range)
include hdual
namespace GlobalTheory.PointLattice
theorem _root_.solution (hfin : Module.Finite (𝓞 E) Λ)
    (hspan : Submodule.span E (Λ : Set (n → E)) = ⊤) (g : GL n 𝒜)
    (hg : g ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F)) (x : n → E) :
    x ∈ CS.globLat g Λ ↔
      ∀ y ∈ CS.globLat g Λ, hform (σ : E →+* E) J y x ∈ (algebraMap (𝓞 E) E).range := by
  have hint := integral_of_selfDual σ J Λ hdual
  constructor
  · intro hx y hy
    have h := csScale_glob σ J Λ 1 hint g hg hy hx
    rw [Int.cast_one, one_mul] at h
    exact mem_range_of_incl (F := F) h
  · intro H
    rw [csGlob_eq, adelstab_mem_iff]
    refine mem_latS_of_integral σ J Λ hdual hspan _ fun w hw => ?_
    obtain ⟨u, hu⟩ : ∃ u : n → 𝒜, u = ((g : GL n 𝒜) : Matrix n n 𝒜) *ᵥ w := ⟨_, rfl⟩
    have hw' : w = ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ u := by
      rw [hu, mulVec_mulVec, Units.inv_mul, one_mulVec]
    have huS := csSpan_back csGlob_intAdApprox Λ hfin hspan g u (by rw [← hw']; exact hw)
    have h := csDual_span σ J (CS.globLat g Λ) x H u huS
    have hU : Formalism.UG.cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *
        J.map ι * ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) = J.map ι := inv_mem hg
    rw [hw', hform_mulVec, hU]
    exact h
end GlobalTheory.PointLattice
