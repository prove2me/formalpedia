-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_fourth_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:48.082664+00:00
-- url     : https://prove2.me/submissions/5cef3f7b-27b9-4301-9c35-5b7f77092788

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_1b.hex_3f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segVar_injective
import Theorems.hex_5c.hex_7f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_claimA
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    (m : ℤ → ℤ) (th o : ℤ → ℝ)
    (h1 : XX' O r K F j m th o =
      Submodule.map (segRen F j O (r + K)).toLinearMap (XXZ O (segPairs F j K m th o)))
    (hPol : ∀ (n : ℕ) [NeZero n] (b : Fin (segN F j) → ℕ) (P : PPath n (segN F j) (segLL F j) b)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I → Psi O P.mu I ∈ Pol O n b)
    (hJ1 : ∀ (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
      (P2 : PPath K (segN F j) (segLL F j) b''), jointType (KK O) (segLL F j) P1.mu P2.mu ≤ biPol (KK O) b' b'')
    (hcomb : ∀ (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
      (P2 : PPath K (segN F j) (segLL F j) b''), (P1.mu, P2.mu) ∈ segPairs F j K m th o ↔
        ((P1.mu, P2.mu) ∈ segPPB F j K m th (b' + b'') ∧ ordOK F j o b' b''))
    (hpaths : ∀ (B : Fin (segN F j) → ℕ) (q : (Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ)),
      q ∈ segPPB F j K m th B → ∃ b' b'' : Fin (segN F j) → ℕ, b' + b'' = B ∧
        (∃ P1 : PPath r (segN F j) (segLL F j) b', P1.mu = q.1) ∧
        ∃ P2 : PPath K (segN F j) (segLL F j) b'', P2.mu = q.2)
    (hB3 : ∀ B : Fin (segN F j) → ℕ, (XXZ O (segPPB F j K m th B) : Set _) =
      {f | MvPolynomial.map (algebraMap O (KK O)) f ∈
        ⨆ q ∈ segPPB F j K m th B, jointType (KK O) (segLL F j) q.1 q.2}) :
    (XX' O r K F j m th o : Set (SegRing O r K)) =
      {f | MvPolynomial.map (algebraMap O (KK O)) f ∈ Submodule.map (segRen F j (KK O) (r + K)).toLinearMap
        (⨆ q ∈ segPairs F j K m th o, jointType (KK O) (segLL F j) q.1 q.2)} := by
  classical
  have hA := proj_claimA F j O m th o hPol hJ1 hcomb hpaths hB3
  ext f
  rw [h1]
  constructor
  · rintro ⟨f₀, hf₀, rfl⟩
    exact ⟨_, (hA f₀).mp hf₀, (map_rename _ _ _).symm⟩
  · rintro ⟨t, ht, hte⟩
    have hte' : rename (fun v : Fin (segN F j) × Fin (r + K) => (segE F j v.1, v.2)) t =
        MvPolynomial.map (algebraMap O (KK O)) f := hte
    obtain ⟨f₀, hf₀⟩ := exists_rename_eq_of_vars_subset_range f _ (segVar_injective F j (r + K)) (by
      intro i hi
      have hi' : i ∈ (MvPolynomial.map (algebraMap O (KK O)) f).vars := by
        rw [vars_map_of_injective _ (IsFractionRing.injective O (KK O))]
        exact Finset.mem_coe.mp hi
      rw [← hte'] at hi'
      obtain ⟨x, _, rfl⟩ := mem_vars_rename _ _ hi'
      exact ⟨x, rfl⟩)
    refine ⟨f₀, ?_, hf₀⟩
    rw [SetLike.mem_coe, hA f₀]
    have : MvPolynomial.map (algebraMap O (KK O)) f₀ = t := by
      apply rename_injective _ (segVar_injective F j (r + K))
      rw [← map_rename, hf₀, hte']
    rw [this]
    exact ht
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
