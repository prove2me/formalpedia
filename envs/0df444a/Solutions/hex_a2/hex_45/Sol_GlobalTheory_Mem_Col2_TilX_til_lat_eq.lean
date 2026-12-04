-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.til_lat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:33:35.052483+00:00
-- url     : https://prove2.me/submissions/5e623450-ee18-4f27-864a-51780ecba522

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_fa.hex_26.Thm_GlobalTheory_Mem_Col2_TilX_til_L_eq
import Theorems.hex_06.hex_0b.Thm_GlobalTheory_Mem_Col2_TilX_L_act
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_Mem_Col2_TilX_mulLat_toGLm
import Theorems.hex_db.hex_e7.Thm_Formalism_L2_Col_Deco_L_act
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_e7.hex_b6.Thm_Formalism_L2_Col_piT_dvd_of_mem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_Mem_Col2_PerLaw_til_deco
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution (hI : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (hiX : ∀ x j, iXc (I.rec7 l Z) x j = if h : j.1 < B.R.N B.R.m - 1 then x ⟨j.1, h⟩ else 0) (u : B.Word) (c : (I.stX I.mu0).Cl) :
    Formalism.L2.Forms.mulLat (((I.stp u I.mu0 B.R.m).gam _ ((I.stp u I.mu0 B.R.m).mv (I.perIn u I.mu0).b0 ((I.perIn u I.mu0).tilPt c)) : GL _ _) : Matrix _ _ _)
      ((I.stp u I.mu0 B.R.m).rep ((I.perIn u I.mu0).tilC c)).1.1.deco.1.L =
    (((I.stX I.mu0).rep c).1.1.deco.1.N).map ((iXc (I.rec7 l Z)).restrictScalars (𝓞 (I.rec7 l Z).host.E)) ⊔
      Submodule.span (𝓞 (I.rec7 l Z).host.E) {z0v B X u} := by
  have hPr := (base_fields_primes_ok B X).2.1
  have hm := (I.stp u I.mu0 B.R.m).mv_smul (I.perIn u I.mu0).b0 ((I.perIn u I.mu0).tilPt c)
  obtain ⟨m, hmm⟩ : ∃ m, m = (I.stp u I.mu0 B.R.m).mv (I.perIn u I.mu0).b0 ((I.perIn u I.mu0).tilPt c) := ⟨_, rfl⟩
  rw [← hmm] at hm ⊢
  have e0 : ((I.perIn u I.mu0).tilPt c).1.1.deco = DecoSet.tilH (N_m_succ B.R) ((B.primes X).piT u) ((I.stX I.mu0).rep c).1.1.deco :=
    PerLaw.til_deco hI u I.mu0 _ _
  have e1 : ((I.perIn u I.mu0).tilPt c).1.1.deco.1 =
      ((I.stp u I.mu0 B.R.m).rep ((I.perIn u I.mu0).tilC c)).1.1.deco.1.act m.1.1 m.2.1.1 := by
    have := congrArg (fun d : (I.stp u I.mu0 B.R.m).D (I.perIn u I.mu0).b0 => d.1.1.deco.1) hm
    exact this.symm
  have e2 := L_act ((I.stp u I.mu0 B.R.m).rep ((I.perIn u I.mu0).tilC c)).1.1.deco.2 m.1.2 m.2.1.1
  rw [← e1, e0, til_L_eq (N_m_succ B.R) (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u) (fun P => decoFin_mem_of_mem_divs P.2)
    (piT_dvd_of_mem (base_fields_primes_ok B X).1 hPr u) _ (iXc (I.rec7 l Z)) hiX (z0v B X u) (fun j => rfl)] at e2
  exact (mulLat_toGLm m.1.1 _).trans e2.symm
end GlobalTheory.Mem.Col2.TilX
