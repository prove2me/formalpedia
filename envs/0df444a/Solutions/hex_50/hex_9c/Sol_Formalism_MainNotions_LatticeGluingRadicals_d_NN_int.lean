-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_NN_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:27.972976+00:00
-- url     : https://prove2.me/submissions/072caee4-106b-48e0-8da9-e0ee9c36d443

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_bc.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_add
import Theorems.hex_b1.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_smul
import Theorems.hex_3b.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_X
import Theorems.hex_96.hex_eb.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_X__9c4e4f925b53
import Theorems.hex_1d.hex_e7.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_alt
import Theorems.hex_e0.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_alt_alt
import Theorems.hex_f5.hex_f8.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_sub
import Theorems.hex_54.hex_ae.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_osmul
import Theorems.hex_08.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_mem_lp
import Theorems.hex_a0.hex_05.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_cancel
import Theorems.hex_8a.hex_c4.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_osmul
import Theorems.hex_1f.hex_f7.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_generic_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hI : HInd F F')
    (hU : HU Λ F F') {g : ℕ} (hg : g ≠ 0) (hgen : IsGeneric Λ g F F')
    (P : HeightOneSpectrum (𝓞 E)) {ta ta' : E} {y y' : S.V} (hN : d_NN Λ g F F' P ta ta' y y')
    {a a' : E} (hc : d_Comp F F' (y - y') a a') :
    d_PInt P (a + ta) ∧ d_PInt P (a' - ta') ∧ d_PInt P ((a + ta + (a' - ta')) / g) := by
  obtain ⟨θ, -, l, -, l', -, h1, h2, h3⟩ := hN
  have hll : d_Comp F F' (l - l') (a + ta) (a' - ta') := by
    have e : l - l' = (y - y') + ta • F.fl.z - ta' • F'.fl.z - (θ + y + ta • F.fl.z - l) +
        (θ + y' + ta' • F'.fl.z - l') := by abel
    rw [e]
    have := d_comp_add (d_comp_sub (d_comp_sub (d_comp_add hc
      (d_comp_smul ta (d_comp_alt (F := F) (F' := F'))))
      (d_comp_smul ta' (d_comp_alt_alt (F := F) (F' := F')))) (d_comp_X (F' := F') h1))
      (d_comp_X' (F := F) h2)
    simpa using this
  obtain ⟨s, hs, hsm⟩ := d_mem_lp.1 h3
  unfold NgX at hsm
  obtain ⟨m1, hm1, x', hx', e1⟩ := Submodule.mem_sup.1 hsm
  obtain ⟨m2, hm2, x, hx, e2⟩ := Submodule.mem_sup.1 hm1
  rw [Submodule.ideal_span_singleton_smul] at hm2
  obtain ⟨l₀, hl₀, e3⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm2
  have hgl : d_Comp F F' ((g : E) • l₀) ((s : E) * (a + ta)) ((s : E) * (a' - ta')) := by
    have e : (g : E) • l₀ = s • (l - l') - x - x' := by
      rw [← e1, ← e2, ← e3, d_osmul]
      push_cast
      abel
    rw [e]
    have := d_comp_sub (d_comp_sub (d_comp_osmul s hll) (d_comp_X (F' := F') hx.2))
      (d_comp_X' (F := F) hx'.2)
    simpa using this
  obtain ⟨i1, i2, i3⟩ := d_generic_int hz hz' hI hU hg hgen P hl₀ hgl
  refine ⟨d_PInt_cancel hs i1, d_PInt_cancel hs i2, d_PInt_cancel hs ?_⟩
  have e : (s : E) * ((a + ta + (a' - ta')) / g) = ((s : E) * (a + ta) + (s : E) * (a' - ta')) / g := by
    ring
  rw [e]
  exact i3
end Formalism.MainNotions.LatticeGluingRadicals
