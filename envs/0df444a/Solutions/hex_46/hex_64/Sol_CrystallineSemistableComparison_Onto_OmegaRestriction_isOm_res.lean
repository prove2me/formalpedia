-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.OmegaRestriction.isOm_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:17:57.617316+00:00
-- url     : https://prove2.me/submissions/c5f7dc39-a7cc-4fd1-9a27-d5b46afc8fd5

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Theorems.hex_e7.hex_53.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_form_uniq
import Theorems.hex_dd.hex_c1.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_isForm_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.Onto.OmegaRestriction
theorem _root_.solution {V V' : Z.Opens} (h : V' ≤ V) (k : inU q V' ≤ inU q V) (hFL : FormLaws) (a : ℕ)
    (e : Om K (Sec q V) a →ₗ[K] HV q V a a) (e' : Om K (Sec q V') a →ₗ[K] HV q V' a a)
    (he : IsOm q V a e) (he' : IsOm q V' a e') (ω : Om K (Sec q V) a) :
    (resU (G q a) k).pull a (e ω) = e' (omMap (phi q h) a ω) := by
  have key : ((resU (G q a) k).pull a).comp e = e'.comp (omMap (phi q h) a) := by
    refine LinearMap.ext_on (hFL K (Sec q V) (Sec q V') a).1 ?_
    rintro _ ⟨g₀, g, rfl⟩
    change (resU (G q a) k).pull a (e (form K g₀ g)) = e' (omMap (phi q h) a (form K g₀ g))
    rw [((hFL K (Sec q V) (Sec q V') a).2 (phi q h)).1]
    exact form_uniq q (isForm_res q h k g₀ g _ (he g₀ g)) (he' _ _)
  exact LinearMap.congr_fun key ω
end CrystallineSemistableComparison.Onto.OmegaRestriction
