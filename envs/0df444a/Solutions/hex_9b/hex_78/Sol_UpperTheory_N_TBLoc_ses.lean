-- Prove2me | solution 1 for UpperTheory.N.TBLoc.ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:48.550053+00:00
-- url     : https://prove2.me/submissions/d4cd2716-72de-479f-9cbb-d47a0202d52d

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_e5.hex_93.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenLeTorsion
import Theorems.hex_df.hex_19.Thm_UpperTheory_N_TBLoc_p_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.TBLoc
open Formalism.MainNotions.LocalSituation
variable (S : Sit) [IsTopologicalRing S.LL] [IsDomain S.O] [IsPrincipalIdealRing S.O]
  (Yt : LocLat S.G S.Qp S.LL S.O) (p : Yt.V →ₗ[S.LL] S.LL) (e₀ : Yt.V) (hpe : p e₀ = 1)
  (hp : ∀ g v, p (Yt.ρ g v) = p v) (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap S.O S.LL))
  (he₀ : e₀ ∈ Yt.L.T) (hinj : Function.Injective (algebraMap S.O S.LL))
namespace UpperTheory.N.TBLoc
theorem _root_.solution : IsSESLat (Qp := S.Qp) (incHom S Yt p e₀ hpe hp hint he₀) (projHom S Yt p hp hint hinj) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact Subtype.ext h
  · intro t
    let s : S.LL := t
    refine ⟨s • e₀, ?_⟩
    change p (s • e₀) = s
    rw [map_smul, hpe, smul_eq_mul, mul_one]
  · rintro y ⟨a, rfl⟩
    exact ⟨a • e₀, Yt.L.T.smul_mem a he₀, p_smul S Yt p e₀ hpe a⟩
  · intro x
    change p x = 0 ↔ ∃ y : LinearMap.ker p, (y : Yt.V) = x
    constructor
    · intro h
      exact ⟨⟨x, h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  · intro y hy
    exact hy
end UpperTheory.N.TBLoc
