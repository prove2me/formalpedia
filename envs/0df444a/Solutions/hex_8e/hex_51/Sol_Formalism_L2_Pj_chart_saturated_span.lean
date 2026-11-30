-- Prove2me | solution 1 for Formalism.L2.Pj.chart_saturated_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:24.429658+00:00
-- url     : https://prove2.me/submissions/609cb4b7-5ba3-49b0-bc74-74b4fdaa5352

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_2c.hex_81.Thm_Formalism_L2_Pj_combT_single
import Theorems.hex_49.hex_e3.Thm_Formalism_L2_Pj_sat_core
import Theorems.hex_e3.hex_5c.Thm_Formalism_L2_Pj_smT_zero_jetTan
import Theorems.hex_17.hex_25.Thm_Formalism_L2_Pj_isComb_iff
import Theorems.hex_78.hex_33.Thm_Formalism_L2_Pj_isTan_kapI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
namespace Formalism.L2.Pj
theorem _root_.solution {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (C : IntegralChartA3 Xo c T io y) (τ : E →+* ℂ) :
    LinearIndependent T.V (fun i : Fin (Dw.mult τ) => C.uvecT ⟨τ, i⟩) ∧
    ∀ (v : Fin (chD C.ch) → T.V) (a : T.V), a ≠ 0 →
      a • v ∈ Submodule.span T.V (Set.range fun i : Fin (Dw.mult τ) => C.uvecT ⟨τ, i⟩) →
      v ∈ Submodule.span T.V (Set.range fun i : Fin (Dw.mult τ) => C.uvecT ⟨τ, i⟩) := by
  let D : Fin (chD C.ch) → (tEpsG (𝟙 (Sp T.V)) ⟶ C.I.G.G) := fun j =>
    homAt (𝟙 (Sp T.V))
      (jetTan ((0 : Fin 1), j) : Jet T.V (Fin 1 × Fin (chD C.ch)) (0 + 1) →ₐ[T.V] DualNumber T.V) ≫ C.xT 1
  have hD : ∀ j, smT (𝟙 (Sp T.V)) 0 (D j) = 1 := fun j =>
    smT_zero_jetTan (𝟙 (Sp T.V)) ((0 : Fin 1), j) 0 (C.xT 1) (C.chartT.zero 1)
  have htg : ∀ ℓ, (D ℓ).left = C.tgT ℓ := fun ℓ => by
    have h := (isCombAtG_iff C.I.G (𝟙 (Sp T.V)) D _ _).1 (C.chartT.tan ℓ)
    rwa [combT_single _ D hD] at h
  have htg' : C.tgT = fun j => (D j).left := funext fun j => (htg j).symm
  have key : ∀ a w, IsCombAtG C.I.G (𝟙 (Sp T.V)) C.tgT a w ↔ (combT (𝟙 (Sp T.V)) D a).left = w := by
    intro a w
    rw [htg']
    exact isCombAtG_iff C.I.G (𝟙 (Sp T.V)) D a w
  have hDb : ∀ W, smT (𝟙 (Sp T.V)) 0 W = 1 → ∃! p : Fin (chD C.ch) → T.V, W = combT (𝟙 (Sp T.V)) D p := by
    intro W hW
    obtain ⟨p, hp, hu⟩ := C.tgBasis.2 W.left (isTanAtG_of W hW)
    exact ⟨p, Over.OverMorphism.ext ((key _ _).1 hp).symm, fun q hq => hu q ((key _ _).2 (by rw [← hq]))⟩
  have hUb : ∀ i, kapSat ≫ C.I.ub τ i = combT (𝟙 (Sp T.V)) D (C.uvecT ⟨τ, i⟩) := fun i => by
    apply Over.OverMorphism.ext
    rw [(isCombAtG_iff C.I.G (𝟙 (Sp T.V)) D _ _).1 (C.dirT ⟨τ, i⟩)]
    simp [kapSat]
  refine sat_core (𝟙 (Sp T.V)) D hD hDb (fun i => C.uvecT ⟨τ, i⟩)
    (K := {p : 𝓞 E × T.V // algebraMap T.V T.Fr p.2 = io (embK c τ p.1)})
    (fun k => C.I.G.act.act k.1.1) (fun k => C.I.G.act.hom _) (fun k => k.1.2) ?_ ?_
  · intro i k
    rw [← hUb]
    apply Over.OverMorphism.ext
    have h := C.I.eig τ i k.1.1 k.1.2 k.2
    simp only [Over.comp_left, smT_left, kapSat, Over.homMk_left, Category.id_comp] at h ⊢
    exact h
  · intro W hW hE
    have hEv : IsEigV c io C.I.G τ (kapI ≫ W) := by
      intro a z hz
      have h := congrArg (fun φ => φ.left) (hE ⟨(a, z), hz⟩)
      simp only [Over.comp_left, smT_left, kapI, Over.homMk_left, Category.id_comp] at h ⊢
      exact h
    have e : (fun i => combT (𝟙 (Sp T.V)) D (C.uvecT ⟨τ, i⟩)) = fun i => kapSat ≫ C.I.ub τ i :=
      funext fun i => (hUb i).symm
    rw [e]
    obtain ⟨g, hg, hu⟩ := C.I.basis τ (kapI ≫ W) (isTan_kapI W hW) hEv
    exact ⟨g, (isComb_iff _ _ _).1 hg, fun g' hg' => hu g' ((isComb_iff _ _ _).2 hg')⟩
end Formalism.L2.Pj
