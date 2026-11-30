-- Prove2me | solution 1 for GlobalTheory.ResConjPlace.res_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:48.925673+00:00
-- url     : https://prove2.me/submissions/7e21f707-5a34-4944-99b8-2c01bda0d80c

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSConjGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ResConjPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ResConjPlace
theorem _root_.solution {S k k' : Type} [CommRing S] [CommRing k] [CommRing k'] (r : S →+* k) (r' : S →+* k')
    (σ : S →+* S) (h : ∀ x, r x = 0 → r' (σ x) = 0) (s : S) (p : ℕ) (e : k ≃+* ZMod p) (e' : ZMod p ≃+* k') :
    r' (σ s) = e' (e (r s)) := by
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (e (r s))
  have h1 : r (s - n) = 0 := by
    rw [map_sub, map_intCast, sub_eq_zero]
    apply e.injective
    rw [← hn, map_intCast]
  have h4 := h _ h1
  rw [map_sub, map_intCast, map_sub, map_intCast, sub_eq_zero] at h4
  rw [h4, ← hn, map_intCast]
end GlobalTheory.ResConjPlace
