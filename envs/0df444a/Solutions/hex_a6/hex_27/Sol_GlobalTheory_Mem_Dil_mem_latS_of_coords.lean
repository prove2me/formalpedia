-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.mem_latS_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:10.422432+00:00
-- url     : https://prove2.me/submissions/e6145734-34a8-445d-bf9b-71287051ccc6

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
namespace GlobalTheory.Mem.Dil
theorem _root_.solution {y : Fin n → E ⊗[F] v.adicCompletion F} (u : Fin n → intV E v) (t : Fin n → 𝓞 E)
    (ht : ∀ j, (Pi.single j (algebraMap (𝓞 E) E (t j)) : Fin n → E) ∈ S.Lb)
    (hy : ∀ j, y j = (u j : E ⊗[F] v.adicCompletion F) * ι (algebraMap (𝓞 E) E (t j))) :
    y ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb := by
  classical
  have e : y = ∑ j, u j • (fun i => ι ((Pi.single j (algebraMap (𝓞 E) E (t j)) : Fin n → E) i)) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · show _ = (u i : E ⊗[F] v.adicCompletion F) * ι _
      rw [hy i, Pi.single_eq_same]
    · intro b _ hb
      show (u b : E ⊗[F] v.adicCompletion F) * ι _ = 0
      rw [Pi.single_eq_of_ne (Ne.symm hb), map_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ht j, rfl⟩)
end GlobalTheory.Mem.Dil
