-- Prove2me | solution 2 for GlobalTheory.LvT.Built.TopEq.kerOf_xiTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:39.163871+00:00
-- url     : https://prove2.me/submissions/0b9947e8-411c-4f76-8bd7-62752e66123e

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TopLaw_exists_pass
import Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_TopLaw_smul_comp_smul
import Theorems.hex_2c.hex_1a.Thm_GlobalTheory_TopLaw_xiTop_law
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_f0.hex_6f.Thm_GlobalTheory_TopXiInv_xiTop_invariant
import Theorems.hex_46.hex_87.Thm_GlobalTheory_kerOf_gmap_frames
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TopEq
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
  {u : Pr.Word} {A : Amb X}
namespace GlobalTheory.LvT.Built.TopEq
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true) {T : ChTh W sel mu u m2} (hT : ChTh.Ok (Ch := Ch) cst T)
    (al : L.β (m2 + 1)) (c : TopStep.TopDepth R cst.M) (g : FrmG (L.levG (m2 + 1) al) (L.levQ (m2 + 1) al))
    (g' : FrmG (TopStep.topLevG Ch (rPsymF (R := R) Ch)) (TopStep.topLevQ R sel mu c.pos)) (p : ChPt (R := R) sel mu u (m2 + 1))
    {Y : Set (Sp X.E (R.N (m2 + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N) (p' : ChPt (R := R) sel mu u R.m) :
    kerOf T.top (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) (g • p).deco.1.N (frsF sel mu (g • p)) (g' • p').deco.1.N
        (frsF sel mu (g' • p')) (TopStep.XiTop Ch sel mu cst m2 (g • p) ((fun v => g.1.1 v) '' Y) (g' • p')) =
      frmRho (colValF W sel mu u R.m) _ _ g' ∘ₗ
        kerOf T.top (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p')
          (TopStep.XiTop Ch sel mu cst m2 p Y p') ∘ₗ frmRho (colValF W sel mu u (m2 + 1)) _ _ g⁻¹ := by
  have hY' : (fun v => g.1.1 v) '' Y ∈ ybSet sel mu cst (g • p).deco.1.N := (ybSet_gmap sel mu cst _ g.1.1 Y).2 hY
  have hd := (TopStep.tilOk_of_avoid (mu := mu) hPr hsel u hS).2.2
  obtain ⟨κ, a, hκ, ha, ea⟩ := TopLaw.exists_pass hd g p
  obtain ⟨κ', a', hκ', ha', ea'⟩ := TopLaw.exists_pass hd g' p'
  have key := GlobalTheory.kerOf_gmap_frames T.top (Sall sel mu u) _ (cAof sel mu cst) (cBof sel mu cst u) _ _ _ _
    hT.top g.1 g'.1 p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p') κ⁻¹ κ'⁻¹ (TopStep.XiTop Ch sel mu cst m2 p Y p')
    (TopStep.XiTop Ch sel mu cst m2 (g • p) ((fun v => g.1.1 v) '' Y) (g' • p')) (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K)
    ⟨p.deco.2.lat, p.deco.2.uni⟩ ⟨p'.deco.2.lat, p'.deco.2.uni⟩
    (GlobalTheory.TopXiInv.xiTop_invariant Ch sel mu cst m2 u hPr hL.hm hL.cst_ok hL.depthQ p Y p' hY) fun x =>
      TopLaw.xiTop_law c hX hPr hsel hL (Or.inr ⟨hs, rfl⟩) hY hY' hκ hκ' ha ha' x (TopLaw.phiT_act _ _ _ _ _ _ _)
  rw [funext hκ, funext hκ']
  refine key.trans ?_
  have ei : (∏ P, a P)⁻¹ = (L.levG (m2 + 1) al).chr g.2.1⁻¹ * (L.levQ (m2 + 1) al).chr g.2.2⁻¹ := by
    rw [ea, mul_inv, map_inv, map_inv]
  exact (congrArg (fun z : X.Kˣ => (z : X.K) • _) (congrArg₂ (· * ·) ea' ei)).trans (TopLaw.smul_comp_smul _ _ _ _ _)
end GlobalTheory.LvT.Built.TopEq
