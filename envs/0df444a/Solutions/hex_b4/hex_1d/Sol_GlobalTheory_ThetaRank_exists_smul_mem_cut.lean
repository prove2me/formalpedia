-- Prove2me | solution 1 for GlobalTheory.ThetaRank.exists_smul_mem_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:43.724192+00:00
-- url     : https://prove2.me/submissions/3d22b68c-a96f-4a4b-848e-3b95fec31645

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
import Theorems.hex_03.hex_13.Thm_GlobalTheory_ThetaRank_exists_smul_mem_map
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_ThetaRank_map_allK
import Theorems.hex_3b.hex_a2.Thm_GlobalTheory_ThetaRank_charZero_Ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.ThetaRank
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host))
    (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (C : ClassAt Y i j b k Q ψ) (Z : CxAt Y i j b k Q ψ)
    (h0 : C.ClassSum (Y.MtLat i j b k Q ψ) (Y.thP i j b k Q ψ)) (h1 : Z.OrthSum (allK Y i j b k))
    (h2 : Z.PosScalar (Y.thP i j b k Q ψ)) (h3 : Z.GoodProj (allK Y i j b k) (eK Y i j b k))
    (T : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)) (hT : C.thetaReps ≤ T) :
    ∀ x ∈ ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k),
      ∃ c : X.Ok i k, c ≠ 0 ∧ c • x ∈ T.map (eK Y i j b k) := by
  intro x hx
  haveI := charZero_Ok (X := X) i k
  haveI : CharZero (FractionRing (X.Ok i k)) :=
    (RingHom.charZero_iff (IsFractionRing.injective (X.Ok i k) (FractionRing (X.Ok i k)))).1 inferInstance
  rw [← map_allK] at hx
  have hΛ : ∀ m, ∃ d : X.Ok i k, d ≠ 0 ∧ d • m ∈ Y.MtLat i j b k Q ψ := fun m => by
    obtain ⟨d, hd⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (X.Ok i k)) (FractionRing (X.Ok i k))
      (Y.MtLat i j b k Q ψ : Set (Y.MtV i j b k Q ψ)) m (Y.MtLat_span i j b k Q ψ ▸ Submodule.mem_top)
    rw [Submodule.span_eq] at hd
    exact ⟨d, nonZeroDivisors.coe_ne_zero d, hd⟩
  obtain ⟨c, hc, h⟩ := exists_smul_mem_map C Z hΛ h0 h1 h2 h3 hx
  exact ⟨c, hc, Submodule.map_mono hT h⟩
end GlobalTheory.ThetaRank
