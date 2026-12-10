-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.inWjRg_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:54.456695+00:00
-- url     : https://prove2.me/submissions/6a04f52c-e468-46c1-b6d2-12123ef6b649

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Theorems.hex_8e.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_renV_injective
import Theorems.hex_a6.hex_13.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_liftSubst_rename
import Theorems.hex_83.hex_96.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_inWj_rename_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O]
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (w : O) (r : ℕ) {ι ι' : Type} (LL : LiftLetters ι) (LL' : LiftLetters ι') (e : ι → ι')
    (he : Function.Injective e) (hvec : ∀ i, LL'.vec (e i) = LL.vec i)
    (hpos : ∀ i, LL'.pos (e i) % (f : ℤ) = LL.pos i % (f : ℤ)) {k k' : ℕ} (hk : k = k')
    (g : Matrix (Fin k') (Fin k') (WF p f)) (F : MvPolynomial (ι × Fin k) (KK O)) (j : ℕ) :
    InWjRg p f O w r LL' g (rename (renV e hk) F) j ↔
      InWjRg p f O w r LL (g.submatrix (Fin.cast hk) (Fin.cast hk)) F j := by
  unfold InWjRg
  rw [liftSubst_rename w r LL LL' e hvec hpos hk g F]
  exact inWj_rename_iff _ (renV_injective e he hk) _ _ _
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
