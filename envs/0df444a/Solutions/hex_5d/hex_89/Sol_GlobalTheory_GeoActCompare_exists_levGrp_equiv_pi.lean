-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.exists_levGrp_equiv_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:05.18474+00:00
-- url     : https://prove2.me/submissions/b15f9639-5d58-4c56-b774-e9246da34320

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphism
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_GeoActCompare_exists_glEquiv_of_surjective
import Theorems.hex_4c.hex_02.Thm_GlobalTheory_GeoActCompare_exists_glEquiv_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
open GlobalTheory GlobalTheory.GeoActCompare
namespace GlobalTheory.GeoActCompare
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Pg : Finset (Formalism.L2.DIV.Pl E)), l.Mb = ∏ w ∈ Pg, w.asIdeal → ∀ (hle : ∀ w : ↥Pg, l.Mb ≤ w.1.asIdeal) (r : ℕ) (φ : LaMod Dw l ≃ₗ[𝓞 E] (Fin r → 𝓞 E ⧸ l.Mb)), ∃ ψ : Formalism.L2.DIV.G0 Pg r ≃* LevelLiftConditions.LevGrp Dw l, (∀ (g : Formalism.L2.DIV.G0 Pg r) (Y : Matrix (Fin r) (Fin r) (𝓞 E ⧸ l.Mb)), (∀ q, φ (ψ g q) = Y.mulVec (φ q)) ↔ ∀ w : ↥Pg, Y.map (Ideal.Quotient.factor (hle w)) = (g w).1) ∧ ∀ (g : Formalism.L2.DIV.G0 Pg r) (w : ↥Pg), Units.map (Ideal.Quotient.factor (hle w)).toMonoidHom (LevelLiftConditions.levDet Dw l (ψ g)) = Matrix.GeneralLinearGroup.det (g w) := by
  intro E _ _ _ H Dw l Pg hP hle r φ
  obtain ⟨θ, h1, h2⟩ := exists_glEquiv_of_surjective (A := 𝓞 E) (R := 𝓞 E ⧸ l.Mb) (M := LaMod Dw l)
    Ideal.Quotient.mk_surjective φ
  obtain ⟨η, h3⟩ := exists_glEquiv_pi (crt hP hle) r
  have h4 : ∀ (g : Formalism.L2.DIV.G0 Pg r) (w : ↥Pg), (η g).1.map (Ideal.Quotient.factor (hle w)) = (g w).1 :=
    fun g w => Matrix.ext fun a b => h3 g w a b
  refine ⟨η.trans θ, fun g Y => ?_, fun g w => ?_⟩
  · have h5 : ∀ q, φ ((η.trans θ) g q) = (η g).1.mulVec (φ q) := fun q => h1 (η g) q
    constructor
    · intro h w
      have : Y = (η g).1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun v => ?_
        obtain ⟨q, rfl⟩ := φ.surjective v
        exact ((h q).symm.trans (h5 q))
      rw [this]
      exact h4 g w
    · intro h q
      have : Y = (η g).1 := by
        refine Matrix.ext fun a b => (crt hP hle).injective (funext fun w => ?_)
        rw [h3 g w a b, ← h w]
        rfl
      rw [this]
      exact h5 q
  · have h6 : LevelLiftConditions.levDet Dw l ((η.trans θ) g) = Matrix.GeneralLinearGroup.det (η g) := h2 (η g)
    refine (congrArg _ h6).trans (Units.ext ?_)
    show Ideal.Quotient.factor (hle w) (η g).1.det = (g w).1.det
    rw [RingHom.map_det, ← h4 g w]
    rfl
end GlobalTheory.GeoActCompare
