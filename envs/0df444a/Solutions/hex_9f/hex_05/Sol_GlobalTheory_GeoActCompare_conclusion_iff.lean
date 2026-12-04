-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.conclusion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:20.351991+00:00
-- url     : https://prove2.me/submissions/43492dcd-3c3a-4248-acf4-ceab257f5e2a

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
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_GeoActCompare_exists_groupEquiv
import Theorems.hex_80.hex_80.Thm_GlobalTheory_GeoActCompare_laws_iff
import Theorems.hex_67.hex_aa.Thm_GlobalTheory_GeoActCompare_half_eq_prod
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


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
theorem _root_.solution {T : CoreJ D} (hT : LawsJ T) {j : ℕ} (hj : InR D j) (hr : (D.sp.W j).rank = D.R.r)
    {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)} (hPg : ∀ w, w ∈ Pg ↔ T.Q.l.Mb ≤ w.asIdeal) (β : GL (Fin D.R.r) (EAf D))
    (hβ : LatticeBasisLifts.IsLatBasis (D.sp.W j) hr β) (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* (T.Q.c.F)ˣ) :
    ((∀ g, ∃ γ₀, LatticeBasisLifts.Induces (T.Q.Dw j) T.Q.l (D.sp.W j) hr (T.iota j) β Pg g γ₀) ∧
      ∀ γ : Formalism.L2.DIV.G0 Pg D.R.r → (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La,
        (∀ g, LatticeBasisLifts.Induces (T.Q.Dw j) T.Q.l (D.sp.W j) hr (T.iota j) β Pg g (γ g)) →
          LatticeBasisLifts.LevelActionLaws T j β Pg χ γ) ↔
      LevelLiftConditions.GeoActAt T j (chiProd (fun w => (hPg w.1).1 w.2) χ) := by
  have hV := hT.spaceW j hj
  have hι : LatEmb (D.sp.W j) (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.iota j) := by
    obtain ⟨hr₀, -, -, -, -, -, -, h, -⟩ := hT.adPin j hj T.σ₀ T.toCore.good_σ₀
    have gen : ∀ (V : HSp D) (hV : V.rank = D.R.r), V = D.sp.W j →
        LatEmb V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hV) ∘ₗ T.iota j) →
        LatEmb (D.sp.W j) (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.iota j) := by
      rintro V _ rfl h
      exact h
    exact gen _ hr₀ (hV _ T.toCore.good_σ₀) h
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_groupEquiv T.Q.l (D.sp.W j) hr β hβ (T.iota j) hι Pg (half_eq_prod hT hPg)
    (fun w => (hPg w.1).1 w.2)
  have gen : ∀ (V : HSp D) (hV : V.rank = D.R.r), V = D.sp.W j →
      (∀ g κ, LatticeBasisLifts.IsLift V hV β Pg g κ ↔ LevelLiftConditions.IsLevLift T.Q.l V
        (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hV) ∘ₗ T.iota j) (ψ g) κ) ∧
      ∀ g, (∃ κ, LatticeBasisLifts.IsLift V hV β Pg g κ) → ∃ κ, LatticeBasisLifts.IsLift (D.sp.W j) hr β Pg g κ := by
    rintro V _ rfl
    exact ⟨h1, fun _ h => h⟩
  have hiff := laws_iff T j β Pg χ _ ψ (fun σ hσ hr' => (gen _ hr' (hV σ hσ)).1) (h2 _ χ)
  constructor
  · rintro ⟨-, H⟩
    exact (hiff _ fun g a => by rw [sub_self]; exact zero_mem _).1 (H (fun g => liftLa (ψ g)) h3)
  · intro L
    refine ⟨fun g => ⟨_, h3 g⟩, fun γ hγ => (hiff γ fun g => h4 g _ ?_ (hγ g)).2 L⟩
    have hr₀ : (T.V j T.σ₀).rank = D.R.r := by rw [hV _ T.toCore.good_σ₀]; exact hr
    have G := gen _ hr₀ (hV _ T.toCore.good_σ₀)
    exact G.2 g ((L.lifts T.σ₀ T.toCore.good_σ₀ hr₀ (ψ g)).imp fun κ => (G.1 g κ).2)
end GlobalTheory.GeoActCompare
