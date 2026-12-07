-- Prove2me | solution 1 for GlobalTheory.TrueGeo.arTop_of_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:30:43.536856+00:00
-- url     : https://prove2.me/submissions/52fc6907-a944-4587-ab75-ca8ee4d39d1a

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_26.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUniqueStatement
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Theorems.hex_86.hex_6d.Thm_GlobalTheory_T_arakelov_top_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
namespace GlobalTheory.TrueGeo
theorem _root_.solution : GlobalTheory.Published.ArCalc → GlobalTheory.Published.ArDegree → ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L : HermLB M.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 F) → ℝ), A.Induced M L k cf → A.IsArTop A.arTop ∧ ∀ a : ℝ, (haveI := M.ar.isIntegral; L.IsSelfInter a) → A.arTop = (a / (((k : ℕ) : ℝ) * (A.n : ℕ)) ^ (Y.dim + 1) + ((Y.dim : ℝ) + 1) * A.deg * ∑ᶠ v, cf v) / (Module.finrank ℚ F : ℝ) := by
  intro hc hd F _ _ C Y A M L k cf hI
  have := M.ar.isIntegral
  obtain ⟨h, hh⟩ := (hc.1 _ M.X M.p Y.dim M.ar).1 L
  have hex : ∃ t, A.IsArTop t := ⟨_, M, L, k, cf, _, hI, ⟨h, hh, rfl⟩, rfl⟩
  have htop : A.IsArTop A.arTop := by
    unfold Adl.arTop
    rw [dif_pos hex]
    exact hex.choose_spec
  exact ⟨htop, fun a ha => GlobalTheory.T.arakelov_top_unique hc hd F C Y A _ _ htop ⟨M, L, k, cf, a, hI, ha, rfl⟩⟩
end GlobalTheory.TrueGeo
