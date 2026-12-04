-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.laws_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:57:51.255594+00:00
-- url     : https://prove2.me/submissions/b7ed7c93-11cb-471b-9586-e623f0c2ae4e

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeModStatement
import Definitions.hex_89.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphismStatement
import Definitions.hex_4f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverseStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProductStatement
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Theorems.hex_47.hex_58.Thm_GlobalTheory_GeoActCompare_act_transport
import Theorems.hex_fe.hex_8f.Thm_GlobalTheory_GeoActCompare_readAd_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a6.hex_00.Thm_Formalism_L2_PjFree_lieFac_pos
import Theorems.hex_92.hex_76.Thm_Formalism_L2_Pj_lieFac_pos
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.GeoActCompare
theorem _root_.solution (T : CoreJ D) (j : ℕ) (β : GL (Fin D.R.r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E))
    (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* (T.Q.c.F)ˣ) (χ' : (𝓞 D.host.E ⧸ T.Q.l.Mb)ˣ →* (T.Q.c.F)ˣ)
    (ψ : Formalism.L2.DIV.G0 Pg D.R.r ≃* LevelLiftConditions.LevGrp (T.Q.Dw j) T.Q.l)
    (hl : ∀ σ, GoodEmb T.Q.c σ → ∀ (hr : (T.V j σ).rank = D.R.r) g κ, LatticeBasisLifts.IsLift (T.V j σ) hr β Pg g κ ↔
      LevelLiftConditions.IsLevLift T.Q.l (T.V j σ) (LevelLiftConditions.iotaAt T j σ hr) (ψ g) κ)
    (hχ : ∀ g, χ' (LevelLiftConditions.levDet _ _ (ψ g)) = LatticeBasisLifts.chiDetG0 Pg D.R.r χ g)
    (γ : Formalism.L2.DIV.G0 Pg D.R.r → (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La)
    (hγ : ∀ g a, γ g a - liftLa (ψ g) a ∈ T.Q.l.Mb • (⊤ : Submodule (𝓞 D.host.E) (T.Q.Dw j).La)) :
    LatticeBasisLifts.LevelActionLaws T j β Pg χ γ ↔ LevelLiftConditions.GeoActAt T j χ' := by
  obtain ⟨h1, h2⟩ := act_transport (Xo := T.Q.Xo j) T.Q.c ψ γ hγ
  have hg : ∀ g, LatticeBasisLifts.geoAct T.toCore j γ g = LevelLiftConditions.geo T j (ψ g) := h1
  have h0 : ∀ a, (lieFac (T.Q.Dw j) (xiR D) a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (lieFac_pos _ _ _).ne'
  constructor
  · intro L
    refine ⟨h2.1 L.act, fun a n hd g => ?_, fun σ hσ hr g => ?_, fun σ hσ hr n hn => ?_, fun a n hd g => ?_⟩
    · obtain ⟨g, rfl⟩ := ψ.surjective g
      exact hg g ▸ L.cusp a n hd g
    · obtain ⟨g, rfl⟩ := ψ.surjective g
      exact (L.lift σ hσ hr g).imp fun κ => (hl σ hσ hr g κ).1
    · obtain ⟨c, hc, H⟩ := L.read σ hσ hr n hn
      refine ⟨c, hc, fun a hd f hf g κ hκ x => ?_⟩
      obtain ⟨g, rfl⟩ := ψ.surjective g
      have e := H a hd g κ ((hl σ hσ hr g κ).2 hκ) f hf x
      rw [readAd_eq, readAd_eq, hg, ← hχ, mul_left_comm] at e
      exact mul_left_cancel₀ (h0 a) e
    · obtain ⟨g, rfl⟩ := ψ.surjective g
      exact hg g ▸ L.integral a n hd g
  · intro L
    refine ⟨h2.2 L.laws, fun a n hd g => ?_, fun σ hσ hr g => ?_, fun σ hσ hr n hn => ?_, fun a n hd g => ?_⟩
    · exact hg g ▸ L.keeps a n hd (ψ g)
    · exact (L.lifts σ hσ hr (ψ g)).imp fun κ => (hl σ hσ hr g κ).2
    · obtain ⟨c, hc, H⟩ := L.equiv σ hσ hr n hn
      refine ⟨c, hc, fun a hd g κ hκ f hf x => ?_⟩
      rw [readAd_eq, readAd_eq, hg, H a hd f hf (ψ g) κ ((hl σ hσ hr g κ).1 hκ) x, hχ, mul_left_comm]
    · exact hg g ▸ L.integral a n hd (ψ g)
end GlobalTheory.GeoActCompare
