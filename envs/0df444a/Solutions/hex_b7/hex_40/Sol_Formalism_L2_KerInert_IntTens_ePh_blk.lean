-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.ePh_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:53:14.992499+00:00
-- url     : https://prove2.me/submissions/0077dcee-a145-42f6-9eb3-31dc0200b758

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_ab.hex_07.Thm_Formalism_L2_KerInert_IntTens_rename_psubst
import Theorems.hex_a8.hex_5f.Thm_Formalism_L2_KerInert_IntTens_rename_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution (hp2 : p ≠ 2) (r : ℕ) :
    ePh lam Λ C wq (n' * n * r) = ∏ I : Fin n', ∏ J : Fin n, MvPowerSeries.rename (idxK r I J) (ePh lam Λ C wq r) := by
  unfold ePh
  rw [if_neg hp2, if_neg hp2, ← (eIdx n' n r).prod_comp, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun I _ => Finset.prod_congr rfl fun J _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [rename_inv, rename_psubst _ (MvPowerSeries.constantCoeff_X k), MvPowerSeries.rename_X]
  rfl
end Formalism.L2.KerInert.IntTens
