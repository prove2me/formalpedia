-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DiaChart.dilTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:56:28.964928+00:00
-- url     : https://prove2.me/submissions/1786a172-4368-4224-8503-d7e72238ae66

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMulStatement
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetFramesInvariantRationalUnitaryStatement
import Definitions.hex_28.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrimeStatement
import Definitions.hex_98.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRowStatement
import Definitions.hex_36.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnCharts
import Theorems.hex_5e.hex_83.Thm_GlobalTheory_Mem_Col2_DiaChart_cosetIn_rep
import Theorems.hex_0c.hex_2f.Thm_GlobalTheory_Mem_Col2_DiaChart_exists_level
import Theorems.hex_e1.hex_7f.Thm_GlobalTheory_Mem_Col2_DiaChart_isPt_dia
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_ed.Thm_GlobalTheory_Mem_FieldsLaws_embLL_comp_emb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_21.hex_71.Thm_GlobalTheory_T_trueColumn_spaces_standard_in_frameCoords
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaChart
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.DiaChart
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (bad : Set (HeightOneSpectrum (𝓞 B.host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))) (eY : (I.chain l u a).Y i ≃ Formalism.L2.Forms.Fr (I.rec7 l Z) i hi) (eV : (I.atT l u a).vT ≃ {v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) // (B.T u : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal}), I.ReadsK l Z u a i hi chOf K → (∀ β, FunKilled (K β).lev (X.piT u)) → I.IdY l Z u a i hi eY → I.IdV l u a eV → DilationCompatibleChart (D := (I.rec7 l Z)) (I.fm l u a) eY eV chOf (lat := fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) K := by
  intro B X I hI hPins l Z u a i hi bad Ch chOf K eY eV hR hs hY hV
  obtain ⟨k, hR⟩ := hR
  have hJ := ((GlobalTheory.T.trueColumn_spaces_standard_in_frameCoords I hI hPins l Z).2.2.2 i hi).1
  have hch : ∀ v s c, chOf ((I.fm l u a).dil i v s c) = chOf c := fun v s c =>
    (hR.key _ _).2 ⟨rfl, cosetIn_rep I l u a i v s c⟩
  have hy : ∀ β (c : {c // chOf c = β}), ((K β).y c).1 = ((K (chOf c.1)).y ⟨c.1, rfl⟩).1 := by
    rintro _ ⟨c, rfl⟩
    rfl
  have key : ∀ v (s : ((I.atT l u a).Fv v)ˣ) (z : ℤ), (z : (I.atT l u a).Fv v) = s → ∀ β (c : {c // chOf c = β}) δ,
      IsDia (K β).lev (eV v).1 (eV v).2 z δ → ∃ x : (K β).lev.U,
        ((K β).y c * δ).1 = bc (n := Fin ((I.rec7 l Z).R.N i)) (inclE (F := (I.rec7 l Z).host.F) (E := (I.rec7 l Z).host.E)
          (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F))
          ((I.stp u a i).gam c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1))) *
            ((K β).y ⟨(I.fm l u a).dil i v s c.1, (hch v s c.1).trans c.2⟩).1 * x.1 ∧
        (((K β).lev.chi x : ℂˣ) : ℂ) =
          B.embLL (((I.stp u a i).chr c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1)) : B.LLˣ) : B.LL) := by
    rintro v s z hz _ ⟨c, rfl⟩ δ hδ
    have h1 := isPt_dia I hI l u a i hR v s c hJ (K (chOf c)).lev rfl (eV v).1 (eV v).2 (hV v) (hs _ _ _) z hz δ hδ
    obtain ⟨x, hx1, hx2⟩ := exists_level I l u a i hR v s c δ.1 h1 (chOf c) (hch v s c)
    refine ⟨x, ?_, hx2⟩
    rw [hy (chOf c) ⟨(I.fm l u a).dil i v s c, _⟩]
    exact hx1
  have hU : ∀ b (g : (I.stp u a i).G b), (I.stp u a i).gam b g ∈
      UJ (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) i hi) := fun b g => by
    rw [hJ]
    show cT _ _ * 1 * _ = 1
    rw [mul_one]
    exact ((l.ch u a).step i).unit b g
  refine ⟨hch, fun v s z hz β c δ hδ => ?_, fun v s z hz β c δ hδ g hg => ?_⟩
  · obtain ⟨x, hx, -⟩ := key v s z hz β c δ hδ
    refine (DoubleCoset.eq _ _ _ _).2 ?_
    have hγ := hU c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1))
    have hxU := (((K β).lev.U_eq x.1).1 x.2).1
    have hγ' : bc (n := Fin ((I.rec7 l Z).R.N i)) (inclE (F := (I.rec7 l Z).host.F) (E := (I.rec7 l Z).host.E)
        (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F))
        ((I.stp u a i).gam c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1))) ∈
          UPts (sigD (I.rec7 l Z)) (gramN (I.rec7 l Z) i hi) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) := by
      have := mul_mem (mul_mem ((K β).y c * δ).2 (inv_mem hxU))
        (inv_mem ((K β).y ⟨(I.fm l u a).dil i v s c.1, (hch v s c.1).trans c.2⟩).2)
      rwa [hx, mul_inv_cancel_right, mul_inv_cancel_right] at this
    exact ⟨⟨_, hγ'⟩, ⟨_, hγ, rfl⟩, ⟨x.1, hxU⟩, x.2, Subtype.ext hx⟩
  · obtain ⟨x, hx, hc⟩ := key v s z hz β c δ hδ
    funext t
    have h1 := hg _ (hU c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1))) _ ((K β).y c * δ) x hx (eY t)
      (eY (frMul B.fields.emb B.embLL ((I.stp u a i).gam c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1)))⁻¹ t)) (fun τ => by
        rw [hY, hY]
        have e := congrArg (fun q => q.1 τ) ((frEquiv B.fields.emb B.embLL
          ((I.stp u a i).gam c.1.1 ((I.stp u a i).mv c.1.1 (dp I u a i v s c.1)))).apply_symm_apply t)
        refine e.symm.trans ?_
        have e2 : embAt B.embLL B.fields.emb τ = Formalism.L2.Forms.embT (I.rec7 l Z) τ := FieldsLaws.embLL_comp_emb B τ
        unfold Formalism.L2.Forms.atInf
        rw [← e2]
        rfl)
    rw [h1, hc]
    rfl
end GlobalTheory.Mem.Col2.DiaChart
