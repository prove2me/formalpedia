-- Prove2me | solution 1 for GlobalTheory.UnitResidue.add_mem_idealHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:01:17.622123+00:00
-- url     : https://prove2.me/submissions/6b0c9fdb-b730-4407-9560-12192c0da5a5

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
namespace GlobalTheory.UnitResidue
theorem _root_.solution (D : D7) (I : Ideal (𝓞 D.host.E)) (N : ℕ) (hN : (N : 𝓞 D.host.E) ∈ I)
    (b u : 𝓞 D.host.E) (hb : b - u ∈ I) (w : Af D.host.F ⊗[D.host.F] D.host.E) (hw : w ∈ intAE D)
    (h1 : (1 : Af D.host.F ⊗[D.host.F] D.host.E) ∈ intAE D) :
    (1 : Af D.host.F) ⊗ₜ[D.host.F] (b : D.host.E) + (N : Af D.host.F ⊗[D.host.F] D.host.E) * w -
      (1 : Af D.host.F) ⊗ₜ[D.host.F] (u : D.host.E) ∈ GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions.idealHat D I := by
  have e : (1 : Af D.host.F) ⊗ₜ[D.host.F] (b : D.host.E) + (N : Af D.host.F ⊗[D.host.F] D.host.E) * w -
      (1 : Af D.host.F) ⊗ₜ[D.host.F] (u : D.host.E) =
      (1 : Af D.host.F) ⊗ₜ[D.host.F] ((b - u : 𝓞 D.host.E) : D.host.E) * 1 +
      (1 : Af D.host.F) ⊗ₜ[D.host.F] ((N : 𝓞 D.host.E) : D.host.E) * w := by
    have e1 : ((b - u : 𝓞 D.host.E) : D.host.E) = (b : D.host.E) - u := rfl
    have e2 : (1 : Af D.host.F) ⊗ₜ[D.host.F] ((N : 𝓞 D.host.E) : D.host.E) =
        (N : Af D.host.F ⊗[D.host.F] D.host.E) :=
      map_natCast ((Algebra.TensorProduct.includeRight (R := D.host.F) (A := Af D.host.F)
        (B := D.host.E)).toRingHom.comp (algebraMap (𝓞 D.host.E) D.host.E)) N
    rw [e1, e2, TensorProduct.tmul_sub]
    ring
  rw [e]
  exact add_mem (AddSubgroup.subset_closure ⟨_, hb, 1, h1, rfl⟩) (AddSubgroup.subset_closure ⟨_, hN, w, hw, rfl⟩)
end GlobalTheory.UnitResidue
