-- Prove2me | solution 1 for LevelTowerAlt.linearIndependent_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:14:46.889047+00:00
-- url     : https://prove2.me/submissions/43abc585-85b9-468b-acac-6ffe3ad38df9

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Theorems.hex_5a.hex_31.Thm_LevelTowerAlt_coeff_eq_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
variable {s : Ψ ⊕ Ψ} {r k : ℕ} {w : Fin r → V} {q : Fin k → A.Λ}
namespace LevelTowerAlt
theorem _root_.solution (hb : LinearIndependent L (Fin.append w fun c => (q c : V)))
    (h4 : ∀ x ∈ A.tor s, x ∈ Submodule.span L (Set.range w)) (hq : ∀ c, (q c : V) ∈ A.eig s) :
    LinearIndependent (𝓞 L) fun c => A.f (q c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : A.f (∑ c, g c • q c) = 0 := by simpa only [map_sum, map_smul] using hg
  have h2 := (A.ker _).1 h1
  have e : ((∑ c, g c • q c : A.Λ) : V) = ∑ c, g c • (q c : V) := by simp
  rw [e] at h2
  have h3 : ∑ c, g c • (q c : V) ∈ A.eig s := sum_mem fun c _ => (A.eig s).smul_mem _ (hq c)
  exact congrFun (coeff_eq_zero hb g (h4 _ ⟨h2, h3.2⟩)) j
end LevelTowerAlt
