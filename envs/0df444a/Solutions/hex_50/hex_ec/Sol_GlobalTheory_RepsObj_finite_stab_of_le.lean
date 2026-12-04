-- Prove2me | solution 1 for GlobalTheory.RepsObj.finite_stab_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:14:16.218579+00:00
-- url     : https://prove2.me/submissions/503c68aa-7422-44d9-ad7f-2d2c6616f29e

import Mathlib
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Theorems.hex_b9.hex_8e.Thm_GlobalTheory_RepsObj_finite_stab
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_AdLat_Translate_mulVec_mem_hat
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_cf.hex_d8.Thm_GlobalTheory_PrincInLevel_eq_latC
import Theorems.hex_f9.hex_4b.Thm_GlobalTheory_RepsCompare_finite_stab
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_RepsCompare_mulVec_mem_hat
import Theorems.hex_bf.hex_e6.Thm_GlobalTheory_StabCompact_exists_compact_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsObj
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting hiding levJ
variable {D : D7}
namespace GlobalTheory.RepsObj
theorem _root_.solution {V : HSp D} (hV : ∀ τ, (gramAt D V τ).PosDef) {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Lat V}
    (hβ : IsSDFrame V β Λ 1) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) {J : Subgroup (Bridge.Gf V)} (hle : J ≤ (levEnv V β L).J)
    (g : Bridge.Gf V) : Finite (Bridge.stab (Bridge.ratF V) J g) := by
  obtain ⟨-, -, hfg, hsp, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  rw [← GlobalTheory.PrincInLevel.eq_latC hβ] at hfg hsp
  obtain ⟨C, hC, hCe⟩ := GlobalTheory.StabCompact.exists_compact_entries D.host.F D.host.E Λ hfg hsp
  exact finite_stab V hV J hC (fun k hk => hCe _ fun y hy => GlobalTheory.RepsCompare.mulVec_mem_hat hβ L (hle hk) hy) g
end GlobalTheory.RepsObj
