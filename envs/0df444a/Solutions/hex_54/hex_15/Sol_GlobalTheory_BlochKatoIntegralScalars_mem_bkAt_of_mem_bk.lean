-- Prove2me | solution 1 for GlobalTheory.BlochKatoIntegralScalars.mem_bkAt_of_mem_bk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:17:25.495215+00:00
-- url     : https://prove2.me/submissions/a29e23b1-34b7-4ad5-9d29-f768ef10a233

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Theorems.hex_bb.hex_e9.Thm_GlobalTheory_BlochKatoIntegralScalars_mem_crysSpan_of_rational
import Theorems.hex_29.hex_1b.Thm_GlobalTheory_BlochKatoIntegralScalars_Trep_eq_actDiv
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_BlochKatoIntegralScalars_mem_of_mk_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars
namespace GlobalTheory.BlochKatoIntegralScalars
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ) (ψ : GE D →* (D.ntw.Ok i k)ˣ) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i)), (∀ σ ∈ decAt D v, ψ σ = 1) → ∀ z : ReciprocityTheory.Gal.Z1 (Gen.Trep i s k ψ), ReciprocityTheory.Gal.resH1 (Gen.Trep i s k ψ) (decAt D v).subtype continuous_subtype_val (Submodule.Quotient.mk z) ∈ Gen.bk (bk0 D) i s k ψ v → (z : GE D → Fin D.R.r → KmodO (D.ntw.Ok i k)) ∈ bkAt (D.ntwbr i v hv) (D.loc (D.ntw.l i)) (toOk D i k) (latT D i s) := by
  intro D i s k ψ v hv hψ z hz
  replace hz := ((Gen.bk.eq_1 (bk0 D) i s k ψ v).trans (dif_pos hv)).le hz
  refine mem_of_mk_mem_span ((Gen.Trep i s k ψ).comp (decAt D v).subtype)
    (crysSpan (D.ntwbr i v hv) (D.loc (D.ntw.l i)) (toOk D i k) (latT D i s) ⊔
      cobOn ((Formalism.MainNotions.N.mapRep (toOk D i k) (latT D i s)).comp (decAt D v).subtype) ⊤) ?_ _ ?_
    (restrictCocycles1 (Gen.Trep i s k ψ) (decAt D v).subtype continuous_subtype_val z) hz
  · intro x
    refine Submodule.mem_sup_right ⟨x, fun g _ => ?_⟩
    exact congrArg (· - x) (Trep_eq_actDiv D i s k ψ g (hψ g g.2) x)
  · rintro x ⟨w, c, y, hc, hy, hw, hx⟩
    refine ⟨w, Submodule.mem_sup_left ?_, hx⟩
    exact mem_crysSpan_of_rational (D.ntwbr i v hv) (D.loc (D.ntw.l i))
      (toOk D i k) ((D.ntw.Ok_inj i k).comp (D.ntw.O_inj i)) (latT D i s) c hc y hy _ hw
end GlobalTheory.BlochKatoIntegralScalars
