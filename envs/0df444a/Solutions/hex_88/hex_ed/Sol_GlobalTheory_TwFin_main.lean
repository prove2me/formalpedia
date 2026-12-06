-- Prove2me | solution 1 for GlobalTheory.TwFin.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:06:36.175176+00:00
-- url     : https://prove2.me/submissions/1505c0db-d8a2-491b-8250-d040c066a7bb

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_TwFin_prod
import Theorems.hex_4f.hex_91.Thm_GlobalTheory_TwFin_pi
import Theorems.hex_24.hex_6d.Thm_GlobalTheory_TwFin_map_nrmG
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_T_twisted_finiteness_gl1_unramified
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_T_twisted_finiteness_separable_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFin
namespace GlobalTheory.TwFin
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ), 0 < r → ∀ γ : Gp G, regular₂ G γ → ∀ δ z : Gr G r, IsNrm G r γ δ z → ∀ E : Finset (Gr G r), ∃ D : Finset (Gr G r), ∀ t : Gr G r, t * nrmG (sigG G r) r δ = nrmG (sigG G r) r δ * t → (∃ e ∈ E, ∃ k ∈ KHT p G.m G.n r G.Fw, t⁻¹ * δ * sigG G r t = e * k) → ∃ u ∈ GlobalTheory.BCT.twCent (sigG G r) δ, ∃ d ∈ D, ∃ k ∈ KHT p G.m G.n r G.Fw, t = u * d * k := by
  intro p _ G r hr γ hγ δ z hN
  have e2 : ∀ i, (nrmG (sigG G r) r δ).2 i = nrmRes p (G.Fw i) G.n r (δ.2 i) := fun i =>
    map_nrmG (sigG G r) _ ((Pi.evalMonoidHom _ i).comp (MonoidHom.snd _ _)) (fun x => rfl) r δ
  have hsep : ∀ i, (nrmRes p (G.Fw i) G.n r (δ.2 i)).val.charpoly.Separable := by
    intro i
    rw [← e2, hN]
    have h1 : ((z⁻¹ * inclG G r γ * z).2 i).val =
        ((z.2 i)⁻¹).val * (γ.2 i).val.map ((inclK p (G.Fw i) r : G.Fw i →+* KQ p (G.Fw i) r)) * (z.2 i).val := rfl
    rw [h1, Matrix.coe_units_inv, Matrix.charpoly_units_conj', Matrix.charpoly_map]
    exact (hγ i).map
  have key : TwFin (sigG G r) (KHT p G.m G.n r G.Fw) (δ.1, δ.2)
      ((nrmG (sigG G r) r δ).1, (nrmG (sigG G r) r δ).2) :=
    prod _ _ _ _ _ _ _ _ (GlobalTheory.T.twisted_finiteness_gl1_unramified p r hr _ _) (pi _ _ _ _ fun i => by
      rw [e2 i]; exact GlobalTheory.T.twisted_finiteness_separable_norm p (G.Fw i) inferInstance G.n r hr _ (hsep i))
  exact key
end GlobalTheory.TwFin
