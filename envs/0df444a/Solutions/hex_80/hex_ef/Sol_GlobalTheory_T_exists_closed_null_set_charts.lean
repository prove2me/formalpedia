-- Prove2me | solution 1 for GlobalTheory.T.exists_closed_null_set_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:00.529756+00:00
-- url     : https://prove2.me/submissions/f974298a-d73c-44a2-bf59-70d26f2fe377

import Mathlib
import Definitions.hex_7f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetCharts
import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetChartsStatement
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_6b.hex_d7.Thm_GlobalTheory_Mean4O_CoverExc_exists_exceptional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (e : ℕ) (M : Man e) (I : ManIs M Y) (ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)) (π : ∀ σ, CxPts V.p σ → M.X (ε σ)), Y.dim = e → V.IsDown I ε π → ∀ σ, ∃ T : Set (M.X (ε σ)), IsClosed T ∧ (∀ c : AlgChart Y.str (I.ε (ε σ)) e, MeasureTheory.volume ((tChart I c) '' ((tChart I c).source ∩ T)) = 0) ∧ (∀ c : AlgChart V.p σ e, MeasureTheory.volume (c.e '' (c.e.source ∩ π σ ⁻¹' T)) = 0) ∧ (∀ x ∉ T, (π σ ⁻¹' {x}).encard = V.deg) ∧ ∀ z, π σ z ∉ T → ∃ (c : AlgChart Y.str (I.ε (ε σ)) e) (c' : AlgChart V.p σ e), z ∈ c'.e.source ∧ I.pt _ (π σ z) ∈ c.e.source ∧ ∀ w ∈ c'.e.source, I.pt _ (π σ w) ∈ c.e.source → c'.e w = c.e (I.pt _ (π σ w)) := by
  first | exact @GlobalTheory.Mean4O.CoverExc.exists_exceptional | exact GlobalTheory.Mean4O.CoverExc.exists_exceptional | (intros; apply GlobalTheory.Mean4O.CoverExc.exists_exceptional <;> assumption)
end _root_.GlobalTheory.T
