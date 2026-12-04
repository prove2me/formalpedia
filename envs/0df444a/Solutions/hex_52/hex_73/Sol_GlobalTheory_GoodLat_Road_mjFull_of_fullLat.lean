-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.mjFull_of_fullLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:28.457797+00:00
-- url     : https://prove2.me/submissions/0f35b470-ee04-4c36-af5b-9c0f56c92e1d

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_3f.hex_7a.Thm_GlobalTheory_GoodLat_Road_isKsForm_of_isBaseChange
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_GoodLat_Road_mjFull_of_full
import Theorems.hex_d4.hex_90.Thm_Formalism_IndefR_FWT_mkFull_of
import Theorems.hex_2a.hex_7c.Thm_Formalism_L2_Pj_Core_nrmM_le_one_iff
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
variable {D : D7} (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j)
variable {LL : Type} [Field LL] [NumberField LL] [Algebra T.Q.c.F LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module T.Q.c.F WL] [IsScalarTower T.Q.c.F LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 T.Q.c.F) WL] [IsScalarTower (𝓞 T.Q.c.F) T.Q.c.F WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution (A : FormsL LL T.Q.c.F WL W G) (ι : Cusp T j w →ₗ[T.Q.c.F] WL) (hA : CarriesCusp T j w A ι)
    (hl : FullLat (T.cuspA j (wtA w) w.n) (valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c))
      fun la => isVal_valSet la)
    (J0 : Subgroup G) (lam0 : J0 →* LLˣ) (eC : G → LL) : MjFull A J0 lam0 eC := by
  obtain ⟨hι, hW, hN⟩ := hA
  have hfd : FiniteDimensional T.Q.c.F (Cusp T j w) := by
    obtain ⟨s, hs⟩ := hl.fg
    refine ⟨s, ?_⟩
    rw [← hl.span_eq_top, ← hs, Submodule.span_span_of_tower]
  refine mjFull_of_full A (isKsForm_of_isBaseChange A ι hι hW) (mkFull_of A ι hW (fun x => ?_) hl) J0 lam0 eC
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨f, rfl⟩ := hW ▸ hx
    exact ⟨f, fun la v hv => (T.nrmM_le_one_iff j la ⟨v, hv⟩ _).1 ((hN la f hx).1 (h la) ⟨v, hv⟩), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hx : ι f ∈ A.WK := hW ▸ ⟨f, rfl⟩
    exact ⟨hx, fun la => (hN la f hx).2 fun y => (T.nrmM_le_one_iff j la y _).2 (hf la y.1 y.2)⟩
end GlobalTheory.GoodLat.Road
