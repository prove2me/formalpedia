-- Prove2me | solution 1 for GlobalTheory.OneEmbeddingProbe.aeZero_of_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:49.612823+00:00
-- url     : https://prove2.me/submissions/6a70bb41-8cd8-4744-8c1b-2072f361576e

import Mathlib
import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Theorems.hex_0e.hex_5e.Thm_Formalism_L2_Pj_adelAut_holSub
import Theorems.hex_28.hex_62.Thm_Formalism_L2_Pj_eq_zero_of_orbit
import Theorems.hex_87.hex_c7.Thm_Formalism_L2_Pj_eqv_holSub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneEmbeddingProbe
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r) {V : HSp D} {dict : GA D V → Σ k, Frame (U.X k).Ψ r} {mu : GA D V → ℂ}
  {Kf : Subgroup (GA D V)} {th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {hr : V.rank = r}
namespace GlobalTheory.OneEmbeddingProbe
theorem _root_.solution (hA : AdelAut V dict mu) (hQ : QuotSupp V) (hmu : MuUnit V dict mu)
    (hd : DictIsUnif V dict Kf th hr) : AeDom1 U V dict mu := by
  intro la P hP hae k x hx
  have hA' := adelAut_holSub hA la hP
  have hz : ∀ g, adel V dict mu P g = 0 := hQ _ hA'.2 hA'.1 hae
  have hEq := eqv_holSub U.X la hP
  obtain ⟨g, γ, hγ, b, hb, hg⟩ := hd.2.2.2.2.1 k x hx
  have hdom := hd.2.2.2.1 g
  have h0 := hz g
  change mu g * P (dict g).1 (dict g).2 = 0 at h0
  rw [hg] at h0 hdom
  have hmu0 : mu g ≠ 0 := by
    intro h
    have := hmu.2.1 g
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact eq_zero_of_orbit _ (la k) (P k) (hEq.1 k) (hEq.2 k) hx hγ hb hdom ((mul_eq_zero.1 h0).resolve_left hmu0)
end GlobalTheory.OneEmbeddingProbe
