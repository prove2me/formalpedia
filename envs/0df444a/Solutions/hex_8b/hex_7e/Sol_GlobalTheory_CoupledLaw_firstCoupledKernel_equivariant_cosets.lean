-- Prove2me | solution 1 for GlobalTheory.CoupledLaw.firstCoupledKernel_equivariant_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:29:43.227484+00:00
-- url     : https://prove2.me/submissions/bc1f2c96-8245-4e94-8dec-311c3449bc0a

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Theorems.hex_3b.hex_8e.Thm_GlobalTheory_CoupledLaw_xiCpl1_invariant
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_CoupledLaw_xiCpl1_law
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TopLaw_exists_pass
import Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_TopLaw_smul_comp_smul
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_46.hex_87.Thm_GlobalTheory_kerOf_gmap_frames
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw
noncomputable section
open GlobalTheory GlobalTheory.CoupledLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.CoupledLaw
theorem _root_.solution {u : Pr.Word} {T : ChTh W sel mu u m2} (b : L.β (m2 + 1))
    (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S) (hL : L.Ok Ch sel mu cst G m2)
    (hT : ChTh.Ok (Ch := Ch) cst T) (al : L.β m2) (g : FrmG (L.levG m2 al) (L.levQ m2 al))
    (g₁ : FrmG (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b)) (p : ChPt (R := R) sel mu u m2) (p' : ChPt (R := R) sel mu u (m2 + 1))
    (Y : Set (Sp X.E (R.N (m2 + 1)))) (hp1 : Y ∈ ybSet sel mu cst p'.deco.1.N) :
    cp1K W Ch sel mu cst L T al (g • p) (g₁ • p') ((fun v => g₁.1.1 v) '' Y) =
      frmRho (colValF W sel mu u (m2 + 1)) _ _ g₁ ∘ₗ cp1K W Ch sel mu cst L T al p p' Y ∘ₗ frmRho (colValF W sel mu u m2) _ _ g⁻¹ := by
  have hd := (tilOk_of_avoid (mu := mu) hPr hsel u hS).2.2
  have hp2 : (fun v => g₁.1.1 v) '' Y ∈ ybSet sel mu cst (g₁ • p').deco.1.N := (ybSet_gmap sel mu cst _ g₁.1.1 Y).2 hp1
  obtain ⟨κ, a, hκ, ha, ea⟩ := exists_pass hd g p
  obtain ⟨κ', a', hκ', ha', ea'⟩ := exists_pass hd g₁ p'
  have key := GlobalTheory.kerOf_gmap_frames (T.th m2) (Sall sel mu u) _ (cAof sel mu cst) (cBof sel mu cst u) _ _ _ _ (hT.th m2 le_rfl) g.1 g₁.1
    p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p') κ⁻¹ κ'⁻¹ (XiCpl1 Ch sel mu cst L m2 al p p' Y)
    (XiCpl1 Ch sel mu cst L m2 al (g • p) (g₁ • p') ((fun v => g₁.1.1 v) '' Y)) (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K)
    ⟨p.deco.2.lat, p.deco.2.uni⟩ ⟨p'.deco.2.lat, p'.deco.2.uni⟩
    (xiCpl1_invariant hPr hL al p p' Y) fun x =>
      xiCpl1_law hX hPr hL hp1 hp2 hκ hκ' ha ha' x (phiT_act _ _ _ _ _ _ _)
  have e1 : cp1K W Ch sel mu cst L T al p p' Y = _ := if_pos hp1
  have e2 : cp1K W Ch sel mu cst L T al (g • p) (g₁ • p') ((fun v => g₁.1.1 v) '' Y) = _ := if_pos hp2
  refine e2.trans ?_
  rw [e1, funext hκ, funext hκ']
  refine key.trans ?_
  rw [ea, ea', mul_inv, ← map_inv (L.levG m2 al).chr, ← map_inv (L.levQ m2 al).chr]
  exact smul_comp_smul _ _ _ _ _
end GlobalTheory.CoupledLaw
