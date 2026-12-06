-- Prove2me | solution 2 for GlobalTheory.AdIsom.SameAt.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:16.789067+00:00
-- url     : https://prove2.me/submissions/643098be-fd16-4813-9e9e-0602d7f98d6e

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_AdIsom_SameAt_symm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_ae.Thm_GlobalTheory_AdIsom_cjA_idem
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_AdIsom_hA_smul_left
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_cf.hex_7d.Thm_GlobalTheory_AdIsom_idem_mem
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_5b.hex_d8.Thm_GlobalTheory_AdIsom_mem_hat_iff_of_selfDual
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_Member_PrincLevel_smul_mem_hat
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PrincInLevel_smul_mem_hat
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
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
namespace SameAt
theorem _root_.solution {V : HSp D} {Q : Pl D.host.E} {Λ Λ' : Lat V} (h : IsSelfDualC V Λ) (h' : IsSelfDualC V Λ')
    (H : SameAt (cP Q) Λ Λ') : SameAt Q Λ Λ' := by
  have key : ∀ {Λ Λ' : Lat V}, IsSelfDualC V Λ → IsSelfDualC V Λ' → SameAt (cP Q) Λ Λ' → ∀ y,
      idem Q • y ∈ hat Λ → idem Q • y ∈ hat Λ' := by
    intro Λ Λ' h h' H y hy
    rw [mem_hat_iff_of_selfDual h']
    intro x hx
    have := (mem_hat_iff_of_selfDual h _).1 hy _ ((H x).2 (smul_mem_hat (idem_mem _) hx))
    rw [hA_smul_left, hA_smul_right, cjA_idem, ← mul_assoc, idem_mul_self] at this
    rwa [hA_smul_right, cjA_idem]
  exact fun y => ⟨key h h' H y, key h' h H.symm y⟩
end SameAt
end GlobalTheory.AdIsom
