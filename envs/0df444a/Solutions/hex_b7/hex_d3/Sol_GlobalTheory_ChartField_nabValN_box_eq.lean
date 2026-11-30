-- Prove2me | solution 1 for GlobalTheory.ChartField.nabValN_box_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:19.857233+00:00
-- url     : https://prove2.me/submissions/0db594d7-0fbd-4438-8541-7e0911f0af20

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NabValNTransport
import Theorems.hex_b9.hex_7c.Thm_GlobalTheory_ChartField_nabValN_transport
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_ChartField_jeq_box
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_86.hex_75.Thm_GlobalTheory_FrameBiextId_ac_val
import Theorems.hex_20.hex_95.Thm_GlobalTheory_PowGerm_nabJet
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_be.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_map_id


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
open GlobalTheory.ChartCmp GlobalTheory.ChartVal GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartField
namespace GlobalTheory.ChartField
theorem _root_.solution (d : ℕ) (O : Type) [CommRing O] [StarRing O] [Module.Free ℤ O]
    [Module.Finite ℤ O] [IsReduced O] (k : Type) [Field k] [Algebra ℚ k] (B B' : FB k d O)
    (Φ Ψ : Q k d 1) (h h' : PS k 2 d) (hh : B.IsCanonGauge k h) (hh' : B'.IsCanonGauge k h')
    (T : Type) [Fintype T] (r : T → ℕ) (cc : T → T) (isX : T → Prop) (σ : T → O →+* k) (h1 : ∀ τ, cc (cc τ) = τ)
    (h2 : ∀ τ, isX τ ∨ isX (cc τ)) (h3 : ∀ τ a, σ (cc τ) a = σ τ (star a))
    (h4 : ∀ τ τ', τ ≠ τ' → ∃ a, IsUnit (σ τ a - σ τ' a)) (u u' : (Σ τ : T, Fin (r τ)) → Fin d → k)
    (hu' : ∀ l a, (dAct k B' a).mulVec (u' l) = σ l.1 a • u' l)
    (hu : ∀ l, u l = (dLin Φ.1).mulVec (u' l)) (n : ℕ) (P : MvPolynomial (Letter T r n) k)
    (hP : P ∈ harmK r n k cc isX (fun _ => 1)) (w0 : O) (q : ℕ) (f f' : Fin n → PS k 1 d)
    (ε : PS k 2 d) (hε : JRel (P.totalDegree + 2) B B' Φ.1 Ψ.1 ε)
    (hf : ∀ b, JEq (P.totalDegree + 2) (ev ![Φ.1] (f b))
      (f' b * ev (n := 1) ![pt k d 0, comp1 (B'.A.act w0) (pt k d 0)] ε ^ q)) :
    nabValN B k h w0 q (GlobalTheory.PowGerm.boxSer f) (fun ℓ : Letter T r n => ℓ.2.2)
      (fun ℓ : Letter T r n => u ⟨ℓ.1, ℓ.2.1⟩) P =
    nabValN B' k h' w0 q (GlobalTheory.PowGerm.boxSer f') (fun ℓ : Letter T r n => ℓ.2.2)
      (fun ℓ : Letter T r n => u' ⟨ℓ.1, ℓ.2.1⟩) P := by
  have key := nabValN_transport k d O k B B' Φ.1 Ψ.1 h h' hh hh' T r cc isX σ h1 h2 h3 h4 u u' hu'
    (fun l => by rw [hu l]; rfl) n P hP w0 q (GlobalTheory.PowGerm.boxSer f') _ rfl ε hε
  rw [gt_map_id, gt_map_id] at key
  rw [← key]
  have hb := jeq_box Φ Ψ (⟨B'.A.act w0, B'.A.const w0⟩ : Q k d 1) (Subtype.ext ((ac_val Φ Ψ).trans hε.inv.2.2.1)) ε f f' hf
  exact (GlobalTheory.PowGerm.nabJet k d O B k h w0 q n _ _ _).1 P _ _ fun e he => hb e (by omega)
end GlobalTheory.ChartField
