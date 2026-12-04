-- Prove2me | solution 1 for GlobalTheory.HeisCoord.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:49:35.319372+00:00
-- url     : https://prove2.me/submissions/3f710225-5140-4ecc-ae60-5633df025047

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_4b.hex_e9.Thm_GlobalTheory_HeisCoord_fix_of_perp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_49.hex_2d.Thm_GlobalTheory_BesselChar_inv_fix_cols
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_7c.hex_01.Thm_GlobalTheory_BesselChar_perp_fixed
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_9f.hex_7e.Thm_GlobalTheory_Per_FJDat_isIsoSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.HeisCoord
theorem _root_.solution (d : FJDat L A B ι) {g : GA D B} {h : GA D A} (hg : EmbRel B A ι g h) {n : GA D B} (hn : n ∈ d.N) :
    g * n * g⁻¹ ∈ d.N := by
  have he : HMul.hMul (Formalism.L2.Theta.mt B g) (d.eM.map (incA D)) = d.eM.map (incA D) := by
    ext k i
    exact congr_fun (fix_of_perp hg (d.eA i)) k
  have he' := BesselChar.inv_fix_cols (BesselChar.mt_inv_mul B g) he
  rw [FJDat.N, BesselChar.mem_NFlag_iff B d.eM d.isIsoSub.1] at hn ⊢
  rw [BesselChar.mt_mul, BesselChar.mt_mul]
  exact hn.conj he he' (BesselChar.mt_mul_inv B g) (BesselChar.perp_fixed d.eM g⁻¹ he')
end GlobalTheory.HeisCoord
