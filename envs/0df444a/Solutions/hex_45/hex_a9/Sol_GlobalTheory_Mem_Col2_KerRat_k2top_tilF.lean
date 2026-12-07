-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.k2top_tilF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:11:31.919048+00:00
-- url     : https://prove2.me/submissions/302760f4-6cfc-4d46-a7da-780a9e29455c

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_77.hex_81.Thm_GlobalTheory_Mem_Col2_XiTop_tilF
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_Mem_Col2_forgetFr_tilF
import Theorems.hex_f6.hex_d8.Thm_GlobalTheory_Mem_Col2_isLiftFr_forgetFr
import Theorems.hex_47.hex_75.Thm_GlobalTheory_Mem_Col2_tilF_N
import Theorems.hex_63.hex_dc.Thm_GlobalTheory_TopStep_exists_of_isLiftFr
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)
variable {W Ch u}
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hm : R.m = m2 + 2) (hc : cst.Ok) (H : TilOk Pr sel mu u)
    {T : ChTh W sel mu u m2} (hT : TameFr T.top) (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1))))
    (d : XPt Pr R sel mu) :
    topDegreeKTwo W Ch sel mu cst T p Y (tilF sel mu u d) = cp2K W Ch sel mu cst T p Y (toRow sel mu d) := by
  have hQ : ∀ P : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ P.1.asIdeal := fun P => H.2.1 (TopStep.inQ Pr sel mu P)
  have e0 := forgetFr_tilF sel mu hPr u hQ d
  unfold topDegreeKTwo cp2K
  split_ifs with hY
  · have hκ : ∀ P : rowSG Pr sel mu, ∃ κ : GLint X.E (R.N R.m) P.1, redGL _ P.1 κ = 1 ∧
        frsF sel mu (tilF sel mu u d) P = frsT sel mu u (toRow sel mu d) P * κ.1 := fun P => by
      refine exists_of_isLiftFr ?_ (liftFr_spec (tilQ sel mu u (toRow sel mu d)).2 P)
      rw [← e0]
      unfold frsF
      split_ifs with hP
      · have h := liftFr_spec (tilF sel mu u d).deco.2 ⟨P.1, hP⟩
        refine ⟨h.1, fun x hx => ?_⟩
        exact (congrFun (forgetDeco_be_of_mem _ P hP) _).trans (h.2 x hx)
      · exact isLiftFr_forgetFr _ P hP
    choose κ hκ e using hκ
    rw [XiTop_tilF Ch sel mu cst hX hPr hsel hc H hm p hY, funext e, tilF_N sel mu hPr u hQ]
    unfold kerOf
    refine congrArg (latSum _ _) (funext fun x => congrArg _ ?_)
    exact hT _ _ _ _ _ _ κ ⟨p.deco.2.lat, p.deco.2.uni⟩ ⟨(tilQ sel mu u _).2.lat, (tilQ sel mu u _).2.uni⟩ hκ
  · rfl
end GlobalTheory.Mem.Col2.KerRat
