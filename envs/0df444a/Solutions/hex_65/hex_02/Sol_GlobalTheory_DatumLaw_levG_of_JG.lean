-- Prove2me | solution 1 for GlobalTheory.DatumLaw.levG_of_JG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:38:56.568307+00:00
-- url     : https://prove2.me/submissions/d2853ea0-109c-46e0-844a-bd9504bd5aac

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_DatumLaw_ent_div
import Theorems.hex_59.hex_bc.Thm_GlobalTheory_DatumLaw_ent_col
import Theorems.hex_f3.hex_ed.Thm_GlobalTheory_DatumLaw_ent_int
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_SymLevelInv_symIdx_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {k₀ n c : ℕ} {ex : ℕ → ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution {r t : ℕ} (hk : k₀ ≤ n) (hr : r ≤ n + c) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ JG P (qOf P) k₀ r t n c) :
    LevG P r 0 r t (n + c) (entB (qOf P) k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap) := by
  refine ⟨ent_int hg.1, fun p' hp' => ?_, fun i p p' h1 h2 h3 => ?_⟩
  · have h := fun p hp hD => ent_col (p := p) (D := fun l => p' ≤ l) hk (hg.2.2 p' hp').2 hp (by omega) hD
    refine ⟨(h p' (by omega) le_rfl).trans (if_pos rfl), fun p hp hne hz => (h p hp ?_).trans (if_neg hne)⟩
    have e1 := SymLevelInv.symIdx_cases r 0 p
    have e2 := SymLevelInv.symIdx_cases r 0 p'
    unfold Zs at hz
    omega
  · exact ent_div (D := fun l => r + i * t ≤ l) hk (hg.2.1 _ ⟨i, rfl⟩) h2 (by omega) h1 (by omega)
end GlobalTheory.DatumLaw
