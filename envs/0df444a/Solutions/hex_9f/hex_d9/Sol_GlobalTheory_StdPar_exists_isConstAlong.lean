-- Prove2me | solution 1 for GlobalTheory.StdPar.exists_isConstAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:33:48.965336+00:00
-- url     : https://prove2.me/submissions/ce1142fb-3f95-445a-a9db-3330a753d510

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_StdPar_isClosed_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
namespace GlobalTheory.StdPar
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
        ∀ (S : Finset (Fin r)) (φ : GAd σ J → ℂ), Continuous φ → (∀ γ ∈ ratPts σ J, ∀ g, φ (γ * g) = φ g) →
          ∃ c, GlobalTheory.StdPar.IsConstAlong σ J X S φ c := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW S φ _ hφ
  haveI : LocallyCompactSpace (unip σ J X S) := (isClosed_unip S h hJ hW).locallyCompactSpace
  exact ⟨_, GlobalTheory.UAut.isConstTermOn_constTermOn (N := unip σ J X S) fun γ hγ g => hφ γ hγ.1 g⟩
end GlobalTheory.StdPar
