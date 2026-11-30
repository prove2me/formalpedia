-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.shift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:01.525154+00:00
-- url     : https://prove2.me/submissions/01fa770c-ec17-46cc-b0af-9fe1c4eac431

import Definitions.hex_34.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockWithThresholds
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Theorems.hex_0b.hex_1d.Thm_Formalism_MainNotions_ColumnSystems_Pf_lettersAt_update
import Theorems.hex_39.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_levelOK_update
import Theorems.hex_f9.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tailP_mul
import Theorems.hex_a7.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_prodE_update
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ad.hex_59.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_pow
import Theorems.hex_48.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_SSt_mono
import Theorems.hex_50.hex_2d.Thm_Formalism_MainNotions_ColumnSystems_Pf_gen_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : BlockData N} (hT : TieOK D) {thr0 thr' : Fin D.T.q → WithTop ℤ} {j : Fin D.T.t → ℕ} {jp : ℕ}
    (hL : D.LevelOK j jp) (i : Fin D.T.t) (l : ℕ) (hl : l ≤ j i)
    (hthr : ∀ k, thr0 k + ((l : ℤ) : WithTop ℤ) ≤ thr' k)
    {q0 : MvPolynomial (Fin N × Fin r) (KK O)} (hq0 : IsMult O r D.LL.vec D.T.J (tieW hT i) (tieE hT i) q0)
    {y : MvPolynomial (Fin N × Fin r) (KK O)} (hy : y ∈ YjtZ O (r := r) (D.lettersAt j jp) D.T.J thr0)
    {g : MvPolynomial (BVar N r D.T.t) (KK O)} (hg : g ∈ XiPolZ O N r D.T.t (D.B - jp)) :
    D.Ehat O (r := r) i ^ (j i - l) * rename (chainEmb N r D.T.t) q0 ^ l * otherE O r D j i * tailP O r D jp y g ∈
      SSt O r D thr' := by
  have h1 := hq0.pow l (D.lettersAt j jp).deg thr0 y hy
  rw [← lettersAt_update hT hL i l hl] at h1
  have h2 := gen_mem D (fun k => thr0 k + ((l : ℤ) : WithTop ℤ)) (levelOK_update hL i l) h1 hg
  rw [prodE_update, tailP_mul, map_pow] at h2
  have h3 := SSt_mono (O := O) (r := r) D hthr h2
  convert h3 using 1
  ring
end Formalism.MainNotions.ColumnSystems.Pf
