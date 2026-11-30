-- Prove2me | solution 1 for ThreeSum.LightTernarySourceCountHost.physical_count_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:21:29.960095+00:00
-- url     : https://prove2.me/submissions/dfacceb5-dc68-42a7-b914-98626c9db00e

import Definitions.hex_9f.hex_b5.Def_Submission_ThreeSum_LightTernarySourceHost
import Definitions.hex_44.hex_b5.Def_Submission_ThreeSum_LightTernaryCountFrontend
import Definitions.hex_5f.hex_de.Def_Submission_ThreeSum_TernarySourceHostModel
import Definitions.hex_5f.hex_a9.Def_Submission_ThreeSum_LightTernarySourceCountHost
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_07.hex_9b.Thm_Light_MatAt_keep
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_0a.hex_8f.Thm_Light_SegN_keep
import Theorems.hex_db.hex_8e.Thm_Light_Seg_keep
import Theorems.hex_e2.hex_a4.Thm_Light_VecAt_keep
import Theorems.hex_65.hex_54.Thm_ThreeSum_LightTernaryCountFrontend_weighted_count_spec
import Theorems.hex_cf.hex_9e.Thm_ThreeSum_LightTernaryWantedQuery_weighted_count_spec
import Theorems.hex_5e.hex_d1.Thm_ThreeSum_TernaryPhysicalSources_convolution_histograms
import Theorems.hex_be.hex_3b.Thm_ThreeSum_TernarySourceHostModel_physical_homogeneous
import Theorems.hex_ab.hex_03.Thm_ThreeSum_TernaryWeightedPhysicalSources_convolution_histograms


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernarySourceCountHost
open Light
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace ThreeSum.LightTernarySourceCountHost
theorem _root_.solution {lim : Limits} {P : Program}
    {N a b p d t count dst keep : ℕ} (argv : List ℤ) (μ : ℕ → ℤ)
    (S T : Finset (ℕ × ℕ))
    (enumeration : ℕ → TernaryJointType.TritWord N)
    (leftKey leftGroup rightKey rightGroup : ℕ → ℕ)
    (leftWeight rightWeight : ℕ → ℤ)
    (group : ℕ → ℕ) (Q : ℕ → TernaryJointType.TritWord N)
    (hleft : ∀ pair∈S, TernaryBank.rank (enumeration (leftKey pair.2))=a)
    (hright : ∀ pair∈T, TernaryBank.rank (enumeration (rightKey pair.2))=b)
    (hQ : ∀ j<count, TernaryBank.rank (Q j)=a+b)
    (h : Meets lim P p d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=LightTernaryWantedRows.score
        (fun g A => TernaryConvolution.factorial A*
          TernarySourceHostModel.physical S enumeration leftKey leftGroup leftWeight g A)
        (fun g B => TernaryConvolution.factorial B*
          TernarySourceHostModel.physical T enumeration rightKey rightGroup rightWeight g B)
        group Q j)) :
    Meets lim P p d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=TernaryConvolution.factorial (Q j)*
        TernaryWeightedPhysicalSources.pairWeight
          (TernarySourceHostModel.channel S leftGroup (group j))
          (TernarySourceHostModel.channel T rightGroup (group j))
          (fun pair => enumeration (leftKey pair.2))
          (fun pair => enumeration (rightKey pair.2))
          (fun pair => leftWeight pair.1) (fun pair => rightWeight pair.1) (Q j)) := by
  have hc := LightTernaryCountFrontend.weighted_count_spec argv μ
    (TernarySourceHostModel.physical S enumeration leftKey leftGroup leftWeight)
    (TernarySourceHostModel.physical T enumeration rightKey rightGroup rightWeight) group Q
    (fun _ _ => TernarySourceHostModel.physical_homogeneous S enumeration leftKey leftGroup leftWeight a hleft _)
    (fun _ _ => TernarySourceHostModel.physical_homogeneous T enumeration rightKey rightGroup rightWeight b hright _)
    hQ h
  apply hc.mono le_rfl
  intro r ν hv
  refine ⟨hv.1,?_⟩
  intro j hj
  rw [hv.2 j hj]
  unfold TernarySourceHostModel.physical
  rw [TernaryWeightedPhysicalSources.convolution_histograms]
end ThreeSum.LightTernarySourceCountHost
