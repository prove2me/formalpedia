-- Prove2me | solution 2 for GlobalTheory.AdIsom.exists_orth_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:45:52.630095+00:00
-- url     : https://prove2.me/submissions/e9b44a52-ecc6-4a14-8054-556e75b9f5dd

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_AdIsom_sameAt_of_smul_eq
import Theorems.hex_d0.hex_df.Thm_GlobalTheory_AdIsom_eq_of_sameAt
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_AdIsom_SameAt_symm
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_AdIsom_SameAt_conj
import Theorems.hex_de.hex_b4.Thm_GlobalTheory_AdIsom_sameAt_of_isBasisAt
import Theorems.hex_f6.hex_29.Thm_GlobalTheory_AdIsom_isBasisAt_lat
import Theorems.hex_01.hex_ec.Thm_GlobalTheory_AdIsom_isVecBasisAt_of_isBasisAt
import Theorems.hex_0d.hex_94.Thm_GlobalTheory_AdIsom_exists_orth_mix
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_AdIsom_isSelfDualC_of_orth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a9.hex_fe.Thm_GlobalTheory_AdIsom_exists_orth
import Theorems.hex_70.hex_58.Thm_GlobalTheory_AdelicOrthFrame_exists_orth
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution {V : HSp D} {Λ : Lat V} (hΛ : IsSelfDualC V Λ) {S : Finset (Pl D.host.E)}
    (hS : IndefiniteRowSideFullHecke.FlatSpaceComponents.IsSplitSet S) (B : Pl D.host.E → Matrix (Fin V.rank) (Fin V.rank) (EAf D))
    (h : ∀ w ∈ S, IsBasisAt V w Λ (B w)) :
    ∃ β : GL (Fin V.rank) (EAf D), Λ = lat β ∧ gramOf V β = 1 ∧ ∀ w ∈ S, idem w • β.val = B w := by
  obtain ⟨β₀, rfl, h₀⟩ := exists_orth hΛ
  obtain ⟨β, h1, h2, h3⟩ := exists_orth_mix β₀ h₀ hS B fun w hw => isVecBasisAt_of_isBasisAt hΛ.1 (h w hw)
  have hβ := isSelfDualC_of_orth h1
  have hs : ∀ w ∈ S, SameAt w (lat β₀) (lat β) := fun w hw =>
    sameAt_of_isBasisAt (h w hw) (h2 w hw ▸ isBasisAt_lat w β)
  refine ⟨β, eq_of_sameAt hΛ.1 hβ.1 fun Q => ?_, h1, h2⟩
  by_cases hQ : Q ∈ S
  · exact hs Q hQ
  by_cases hQ' : cP Q ∈ S
  · exact SameAt.conj hΛ hβ (hs _ hQ')
  · exact sameAt_of_smul_eq (h3 Q hQ hQ').symm
end GlobalTheory.AdIsom
