-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.side_index_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:29:46.556663+00:00
-- url     : https://prove2.me/submissions/c06219dc-b012-4972-8c65-dbf57da3555c

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_de.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_mul
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_idx_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (Xs Xj I : Submodule E S.V) (hXj : Xj ≤ Xs) (hI : I ≤ Xs) (hsum : Xs ≤ Xj ⊔ I)
    (hd : Xj ⊓ I = ⊥) (P : Submodule (𝓞 E) S.V) (hIP : toO S I ≤ P) (hPX : P ≤ toO S Xs) (hAP : Λ ⊓ toO S Xs ≤ P) :
    g_idx (Λ ⊓ toO S Xs) ((Λ ⊓ toO S Xj) ⊔ (Λ ⊓ toO S I)) * g_idx P ((Λ ⊓ toO S Xs) ⊔ toO S I) =
      g_idx (P ⊓ toO S Xj) (Λ ⊓ toO S Xj) := by
  have hAIX : (Λ ⊓ toO S Xs) ⊔ toO S I ≤ toO S Xs := sup_le inf_le_right (fun x hx => hI hx)
  have hAIP : (Λ ⊓ toO S Xs) ⊔ toO S I ≤ P := sup_le hAP hIP
  have dec : ∀ v ∈ toO S Xs, ∃ xj ∈ Xj, ∃ i ∈ I, xj + i = v := fun v hv => Submodule.mem_sup.1 (hsum hv)
  have e1 : g_idx (Λ ⊓ toO S Xs) ((Λ ⊓ toO S Xj) ⊔ (Λ ⊓ toO S I)) =
      g_idx ((Λ ⊓ toO S Xs) ⊔ toO S I) ((Λ ⊓ toO S Xj) ⊔ toO S I) := by
    refine h_idx_congr le_sup_left (sup_le_sup_left inf_le_right _)
      (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) ?_
    rintro x ⟨hx, hx2⟩
    obtain ⟨f, hf, i, hi, rfl⟩ := Submodule.mem_sup.1 hx2
    refine Submodule.add_mem_sup hf ⟨?_, hi⟩
    have e : i = (f + i) - f := by abel
    rw [e]; exact Λ.sub_mem hx.1 hf.1
  have e2 : g_idx (((Λ ⊓ toO S Xs) ⊔ toO S I) ⊓ toO S Xj) (Λ ⊓ toO S Xj) =
      g_idx ((Λ ⊓ toO S Xs) ⊔ toO S I) ((Λ ⊓ toO S Xj) ⊔ toO S I) := by
    refine h_idx_congr inf_le_left le_sup_left ?_ ?_
    · intro v hv
      obtain ⟨xj, hxj, i, hi, rfl⟩ := dec v (hAIX hv)
      have hi' : i ∈ toO S I := hi
      refine Submodule.add_mem_sup ⟨?_, hxj⟩ (Submodule.mem_sup_right hi')
      have e : xj = (xj + i) - i := by abel
      rw [e]; exact Submodule.sub_mem _ hv (Submodule.mem_sup_right hi')
    · rintro v ⟨⟨-, hvj⟩, hv2⟩
      obtain ⟨f, hf, i, hi, rfl⟩ := Submodule.mem_sup.1 hv2
      have hvj' : f + i ∈ Xj := hvj
      have hf' : f ∈ Xj := hf.2
      have hi' : i ∈ I := hi
      have hi0 : i = 0 := by
        have h1 : i ∈ Xj := by
          have e : i = (f + i) - f := by abel
          rw [e]; exact Xj.sub_mem hvj' hf'
        have h2 : i ∈ Xj ⊓ I := ⟨h1, hi'⟩
        rw [hd] at h2; exact (Submodule.mem_bot E).1 h2
      rw [hi0, add_zero]; exact hf
  have e3 : g_idx (P ⊓ toO S Xj) (((Λ ⊓ toO S Xs) ⊔ toO S I) ⊓ toO S Xj) = g_idx P ((Λ ⊓ toO S Xs) ⊔ toO S I) := by
    refine h_idx_congr inf_le_left inf_le_left ?_ ?_
    · intro v hv
      obtain ⟨xj, hxj, i, hi, rfl⟩ := dec v (hPX hv)
      have hi' : i ∈ toO S I := hi
      refine Submodule.add_mem_sup ⟨?_, hxj⟩ (Submodule.mem_sup_right hi')
      have e : xj = (xj + i) - i := by abel
      rw [e]; exact P.sub_mem hv (hIP hi')
    · rintro v ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
  have hF : Λ ⊓ toO S Xj ≤ ((Λ ⊓ toO S Xs) ⊔ toO S I) ⊓ toO S Xj :=
    fun x hx => ⟨Submodule.mem_sup_left ⟨hx.1, hXj hx.2⟩, hx.2⟩
  have e4 := g_idx_mul hF (inf_le_inf_right (toO S Xj) hAIP)
  rw [e1, ← e2, ← e3, e4]
end Formalism.MainNotions.KappaEndpoints
