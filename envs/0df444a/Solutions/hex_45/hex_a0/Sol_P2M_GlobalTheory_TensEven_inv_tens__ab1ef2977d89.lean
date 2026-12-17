-- Prove2me | solution 1 for P2M_GlobalTheory_TensEven_inv_tens__ab1ef2977d89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:45.856577+00:00
-- url     : https://prove2.me/submissions/d3ee99e7-9df8-4fef-927b-b93547848b34

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensEven
open TopologicalSpace
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
namespace GlobalTheory.TensEven
theorem _root_.solution (T : Tens D D' W) (k : (Fin r × Fin r) × Fin 4) :
    (ι[D'.P.A]).left ≫ tensφ T.pr k = tensφ T.pr k ≫ (ι[D.P.A]).left := by
  have h : ∀ f : D'.P.A ⟶ D.P.A, ι[D'.P.A] ≫ f = f⁻¹ → (ι[D'.P.A]).left ≫ f.left = f.left ≫ (ι[D.P.A]).left :=
    fun f hf => by rw [← Over.comp_left, hf, Hom.inv_def, Over.comp_left]
  have e : ι[D'.P.A] = (𝟙 D'.P.A)⁻¹ := by rw [Hom.inv_def, Category.id_comp]
  have hi : ∀ i, ι[D'.P.A] ≫ T.pr i = (T.pr i)⁻¹ := fun i => by
    have := T.pr_hom i
    rw [e, GrpObj.inv_comp, Category.id_comp]
  obtain ⟨⟨i, j⟩, m⟩ := k
  fin_cases m
  · exact h (T.pr i * T.pr j) (by rw [MonObj.comp_mul, hi, hi, mul_inv])
  · exact h _ (hi i)
  · exact h _ (hi j)
  · exact h (1 : D'.P.A ⟶ D.P.A) (by rw [MonObj.comp_one, inv_one])
end GlobalTheory.TensEven
