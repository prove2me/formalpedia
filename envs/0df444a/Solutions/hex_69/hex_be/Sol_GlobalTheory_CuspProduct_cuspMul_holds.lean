-- Prove2me | solution 1 for GlobalTheory.CuspProduct.cuspMul_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:53:45.186944+00:00
-- url     : https://prove2.me/submissions/747b4da4-0738-4bc9-9e2e-a6e6c99e1bb7

import Mathlib
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemHolSubIff
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_CuspProduct_mem_holSub_iff
import Theorems.hex_d1.hex_d8.Thm_GlobalTheory_CuspProduct_rdU_mul
import Theorems.hex_9d.hex_50.Thm_GlobalTheory_CuspProduct_laU_add
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_65.hex_d7.Thm_Formalism_L2_PjFree_mulC_mem_sec
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspProduct
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.CuspProduct
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ (r : ℕ)
    (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), Formalism.L2.PjFree.CuspMul Xo c U := by
  intro E _ _ _ H Dw l Xo c r U a a' n n' f g hd hd' hf hg
  rw [mem_cusp] at hf hg ⊢
  refine ⟨mulC_mem_sec Xo c a a' n n' hf.1 hg.1, fun σ hσ => ?_⟩
  show rdU (U σ) (f * g) ∈ holSub (U σ).X (laU (U σ) (a + a') (n + n'))
  rw [rdU_mul, mem_holSub_iff]
  intro k
  rw [laU_add (U σ) a a' n n' hd.2 hd'.2 k]
  exact (siegelSpaceAlgebra_holds (E := E) r _ _ _ 0).2.1 _ ((mem_holSub_iff _ _ _).1 (hf.2 σ hσ) k) _
    ((mem_holSub_iff _ _ _).1 (hg.2 σ hσ) k).1
end GlobalTheory.CuspProduct
