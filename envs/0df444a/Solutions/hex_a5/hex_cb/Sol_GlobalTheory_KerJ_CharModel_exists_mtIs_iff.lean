-- Prove2me | solution 1 for GlobalTheory.KerJ.CharModel.exists_mtIs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:36.861916+00:00
-- url     : https://prove2.me/submissions/84f49cf4-aac8-4441-b80e-00c370e1324e

import Mathlib
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_KerJ_CharModel_isFin_finPart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_KerJ_CharModel_eDt_finPart
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_77.hex_39.Thm_GlobalTheory_Mem_Chr_finPartI_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharModel
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr (finPartI finPartI_eq_self unitIdl)
variable {D : D7} {C : CharFrame D} (Dt : DtTied D C) {nch : NChoice D} (Tp : TupTied D C nch)
namespace GlobalTheory.KerJ.CharModel
theorem _root_.solution (hm : 0 < D.R.m) (μ : D.what₂.Tup) :
    (∃ mt, MtIs Dt Tp μ mt) ↔ ∀ a, Dt.eDt a = 1 → (Tp.xi μ).1 (finPartI D.host.E a) = 1 := by
  constructor
  · rintro ⟨mt, h⟩ a ha
    have h1 := h ⟨0, hm⟩ _ (isFin_finPart a)
    have h2 := Dt.muTil_eq ⟨0, hm⟩ _ (isFin_finPart a)
    rw [eDt_finPart, ha, map_one] at h1 h2
    have h3 : (Tp.tup μ ⟨0, hm⟩).1 (finPartI D.host.E a) =
      (C.mu0 ⟨0, hm⟩).1 (finPartI D.host.E a) * (Tp.xi μ).1 (finPartI D.host.E a) := rfl
    rw [h3, ← h2, one_mul] at h1
    exact h1.symm
  · intro h
    let ξ : D.Dt →* ℂˣ := Dt.eDt.liftOfSurjective Dt.surj ⟨(Tp.xi μ).1.comp (finPartI D.host.E), fun a ha => h a ha⟩
    have hξ : ∀ a, ξ (Dt.eDt a) = (Tp.xi μ).1 (finPartI D.host.E a) := fun a =>
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a
    refine ⟨fun j => D.muTil j * ξ, fun j a ha => ?_⟩
    rw [MonoidHom.mul_apply, Dt.muTil_eq j a ha, hξ, finPartI_eq_self ha]
    rfl
end GlobalTheory.KerJ.CharModel
