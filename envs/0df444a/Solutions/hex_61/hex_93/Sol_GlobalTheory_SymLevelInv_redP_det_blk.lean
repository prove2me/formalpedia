-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.redP_det_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:44:49.694889+00:00
-- url     : https://prove2.me/submissions/79422136-34cd-4dd3-a973-df314d46be74

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_SymLevelInv_reduction_det
import Theorems.hex_3d.hex_26.Thm_GlobalTheory_SymLevelInv_entB_zero
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_SymLevelInv_mat_intAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}
namespace GlobalTheory.SymLevelInv
theorem _root_.solution {k₀ rS r t n a : ℕ} (hn : a + t ≤ n)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (ex : ℕ → ℕ) :
    redP P (Matrix.det (Matrix.of fun s s' : Fin t =>
      entB q k₀ 0 n 0 n ex ex g.toLinearMap (a + s.1) (a + s'.1))) =
    Matrix.det (Matrix.of fun s s' : Fin t => redP P (mat g (a + s.1) (a + s'.1))) := by
  have e : (Matrix.of fun s s' : Fin t => entB q k₀ 0 n 0 n ex ex g.toLinearMap (a + s.1) (a + s'.1)) =
      Matrix.of fun s s' : Fin t => mat g (a + s.1) (a + s'.1) := by
    ext s s'
    have := s.2
    have := s'.2
    exact entB_zero q k₀ n ex _ (by omega) (by omega)
  rw [e]
  exact reduction_det P (Matrix.of fun s s' : Fin t => mat g (a + s.1) (a + s'.1))
    fun s s' => mat_intAt hg (a + s.1) (a + s'.1) (by have := s.2; omega)
end GlobalTheory.SymLevelInv
