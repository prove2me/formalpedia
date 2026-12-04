-- Prove2me | solution 1 for GlobalTheory.Glob.JetChainLin.jetC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:02:09.872619+00:00
-- url     : https://prove2.me/submissions/a8a073c8-1103-44a1-b919-7449ab43438a

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubst
import Theorems.hex_ff.hex_c0.Thm_GlobalTheory_Glob_JetChainLin_prod_pow_eq
import Theorems.hex_c6.hex_81.Thm_GlobalTheory_Glob_JetChainLin_derivAt0_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open scoped ContDiff
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.JetChainLin
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.Glob.JetChainLin
theorem _root_.solution (cD : ι → ℂ) (G : VCx ι a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G) (e : DVar ι a b →₀ ℕ) {n : ℕ}
    (f : Fin n → DVar ι a b) (hm : Finsupp.toMultiset e = (↑(List.ofFn f) : Multiset (DVar ι a b))) :
    jetC cD G e = (∏ i, cD (f i).1) * iteratedFDeriv ℂ n G 0 (fun i => coordX (f i)) := by
  rw [derivAt0_eq G hG e f hm, jetC, prod_pow_eq (fun k : DVar ι a b => cD k.1) e f hm]
end GlobalTheory.Glob.JetChainLin
