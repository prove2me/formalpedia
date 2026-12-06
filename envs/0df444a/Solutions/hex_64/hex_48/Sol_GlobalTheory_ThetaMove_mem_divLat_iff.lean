-- Prove2me | solution 1 for GlobalTheory.ThetaMove.mem_divLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:19:17.543917+00:00
-- url     : https://prove2.me/submissions/7f951db7-b4cc-453f-9617-301b8585a717

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_dc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmulMemLocPPerO
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Definitions.hex_96.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqProdLocP
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiIndEqInter
import Definitions.hex_f4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SignedLiftWEq
import Definitions.hex_05.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatSumReindexOfLeSup
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
import Theorems.hex_c5.hex_2d.Thm_GlobalTheory_ThetaMove_PeriodTwist_twO_perO
import Theorems.hex_44.hex_7f.Thm_GlobalTheory_ThetaMove_mem_homAt_iff
import Theorems.hex_df.hex_11.Thm_GlobalTheory_ThetaMove_mem_localization_twist
import Theorems.hex_2c.hex_7c.Thm_GlobalTheory_ThetaMove_negS_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Finset (HeightOneSpectrum (𝓞 E))}
variable {a b : ℕ} {AA : Submodule (𝓞 E) E}
theorem solution {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)}
    (hU : ∀ P ∈ S, localization₂ P.asIdeal AA = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) (h : IsSdLat N) {c : ℕ} (hc : 0 < c) (x : HomE E a b) :
    x ∈ divLat c (homAt S N N') ↔ ∀ P ∈ S, x ∈ localization₂ P.asIdeal (perO AA N (twist₂ N' c fun Q => -expS S Q)) := by
  have h1 : x ∈ divLat c (homAt S N N') ↔ (c : E) • x ∈ homAt S N N' := by
    change (c : 𝓞 E) • x ∈ homAt S N N' ↔ _
    rw [← algebraMap_smul E, map_natCast]
  rw [h1, mem_homAt_iff hU h, ← GlobalTheory.ThetaMove.PeriodTwist.twO_perO E a b AA N N' c _ h.1.fg hc negS_bound]
  refine forall₂_congr fun P hP => ?_
  rw [mem_localization_twist _ hc negS_bound, expS, if_pos hP]
  simp
