-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.PC.cancel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:38:46.482295+00:00
-- url     : https://prove2.me/submissions/b363077a-4d30-4b37-858a-4c7047b7fd89

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_03.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvEx
import Definitions.hex_6d.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvComp
import Definitions.hex_df.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_Cancel
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_28.hex_35.Thm_UpperTheory_V_Z_Kato_Sym_mvComp
import Theorems.hex_99.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_mvEx
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
theorem solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (m : ℕ), 0 < m → ∀ (τ τ' : X.K ≃+* X.K) (s s' : Ω ≃ₐ[ℚ] Ω), admitted X τ s → admitted X τ' s' →
        ∀ (u v : X.K) (P Q R : Pt X m), IsPt X m u v P → IsPt X m (τ u) (τ v) Q → IsPt X m (τ' (τ u)) (τ' (τ v)) R →
          ∀ f, Mv X m τ s P Q 1 → Mv X m (τ.trans τ') (s' * s) P R f → Mv X m τ' s' Q R f := by
  intro Ω _ _ _ ε X m hm τ τ' s s' hτ hτ' u v P Q R hP hQ hR f h1 hf
  obtain ⟨-, -, -, htr, -⟩ := admB Ω ε X
  obtain ⟨g, -, hg⟩ := (mvEx Ω ε X m hm τ' s' hτ' _ _ _ hQ).1 R hR
  have hc := mvComp Ω ε X m hm τ τ' s s' hτ hτ' u v P Q R hP hQ hR 1 g h1 hg
  rw [map_one, one_pow, one_mul] at hc
  have hfg := ((mvEx Ω ε X m hm (τ.trans τ') (s' * s) (htr τ s τ' s' hτ hτ') u v P hP).2.2.2 R hR g f hc).1 hf
  exact ((mvEx Ω ε X m hm τ' s' hτ' _ _ _ hQ).2.2.2 R hR g f hg).2 hfg
