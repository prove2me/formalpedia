-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_typed_Ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:12:02.129145+00:00
-- url     : https://prove2.me/submissions/85aefc7a-78a5-4b1e-8e12-f000e7615fdd

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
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
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (p : PlF D) {T T' : ℕ} (F0 : FlagG (VS D) D.R.rS (T : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS (T' : D.host.E)) (Tn T'n : ℕ)
    (q : (D.s.atP p).Fp) (hq0 : q ≠ 0) :
    Submodule.span (D.s.atP p).Ep (Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f ∪
      Set.range fun a => algebraMap (D.s.atP p).Fp (D.s.atP p).Ep q⁻¹ •
        ((locTerm Z p Λ (lf D F0) F' Tn T'n).f' a - (locTerm Z p Λ (lf D F0) F' Tn T'n).f a)) =
    Submodule.span (D.s.atP p).Ep (Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f ∪
      Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f') := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨a, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (Or.inr ⟨a, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨a, rfl⟩)))
  · rw [Submodule.span_le]
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨a, rfl⟩)
    · have e : (locTerm Z p Λ (lf D F0) F' Tn T'n).f' a = (locTerm Z p Λ (lf D F0) F' Tn T'n).f a +
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep q • (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep q⁻¹ •
            ((locTerm Z p Λ (lf D F0) F' Tn T'n).f' a - (locTerm Z p Λ (lf D F0) F' Tn T'n).f a)) := by
        rw [smul_smul, ← map_mul, mul_inv_cancel₀ hq0, map_one, one_smul, add_sub_cancel]
      rw [SetLike.mem_coe, e]
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨a, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨a, rfl⟩)))
end Formalism.L2.SG.Pf.BBTie
