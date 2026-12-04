-- Prove2me | solution 1 for GlobalTheory.Published.DepthZeroModel.degrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:34:31.584015+00:00
-- url     : https://prove2.me/submissions/6164a085-6c4c-4498-a117-ef08b8d486c7

import Mathlib
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Definitions.hex_13.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TauOneCharacter_88bac91904664109
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e3.hex_23.Thm_GlobalTheory_WeilDeligne_WD_charPol_natDegree
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DepthZeroModel
open GlobalTheory.SerSys.TameGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {g : ℕ} [Fact g.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.Published.DepthZeroModel
theorem _root_.solution {rc : IrrGL (w.adicCompletion E) → WD h} (hr : IsRec h rc) (L : LabelDatum g) (t : G E Ω)
    (ht : t ∈ Ine (F := E) A) (n : ℕ) (σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (w.adicCompletion E)))
    (τ : FDRep ℂ (Gn g n)) (P : (ZMod g)[X]) (hP : IsCuspOf L P τ.character) :
    ((rc (cls σ)).inePol t).natDegree = n ∧ (liftPoly L.teich P).natDegree = n := by
  obtain ⟨a, ha, ε, -, hl⟩ := hr
  refine ⟨by rw [WD.inePol_of_mem_Ine _ ht, WD.charPol_natDegree, hl.dim], ?_⟩
  have := natDegree_multiset_prod_X_sub_C_eq_card ((Formalism.CyclotomicNorms.rootsBar P).map L.teich)
  rw [Multiset.map_map, Multiset.card_map] at this
  refine this.trans ?_
  rw [Formalism.CyclotomicNorms.rootsBar, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map, hP.1.2.2.2]
end GlobalTheory.Published.DepthZeroModel
