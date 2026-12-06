-- Prove2me | solution 1 for GlobalTheory.StdPar.isCuspComp_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:17.724666+00:00
-- url     : https://prove2.me/submissions/9e15b186-97ea-4495-8155-d8c8bd5bfd0e

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Theorems.hex_d4.hex_57.Thm_GlobalTheory_StdPar_isConstAlong_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E} {K : Subgroup (GAd σ J)} {φ : GAd σ J → ℂ}
namespace GlobalTheory.StdPar
theorem _root_.solution (H : GlobalTheory.Published.LanglandsLemmaUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hW : IsWittFrame σ J X Y) (hK : IsMaxCpt σ J K) (hφ : IsCuspOn σ J X Y ∅ K φ) : IsCuspComp σ J X Y ∅ K φ φ := by
  obtain ⟨_, ⟨-, c, h1, h2⟩, -⟩ := (H F E σ h n J hJ r X Y hW K hK ∅ φ hφ.1).1 ∅ le_rfl
  obtain rfl := isConstAlong_empty h1
  exact ⟨hφ, c, h1, fun ψ hψ μ 𝓕 a b g g' => ⟨(h2 ψ hψ μ 𝓕 a b g g').1, (h2 ψ hψ μ 𝓕 a b g g').1, rfl⟩⟩
end GlobalTheory.StdPar
