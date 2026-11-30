-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_PairSymm_holds_63bb933d16fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:14.701675+00:00
-- url     : https://prove2.me/submissions/394a972e-8b3f-4b10-adb8-27c7adde37eb

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_4a.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th
import Theorems.hex_8e.hex_3c.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_Th_swap
import Theorems.hex_da.hex_2f.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_pair_symm
import Theorems.hex_ab.hex_36.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th___48b78e38b5e1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : TermTie D} {u u' : D.what₂.Word}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (X : TermTie D) (u u' : D.what₂.Word) : wordPairSymmetric X u u' := by
  intro p hG1 hG2 hs
  have hP := X.isPair p
  have hF := X.fixed (D.s.pfst p)
  have hne : ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → Gval (X.fl t) (X.fl' t) ≠ 0 := by
    intro t hG
    rw [← X.G_eq t]
    exact (map_ne_zero_iff _ (algebraMap D.host.F D.host.E).injective).2 hG
  have hU' := Formalism.MainNotions.LatticeGluingRadicals.a_HU (X.abelian₂ (D.s.pfst p)) hF.1 (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) hF.2.2.1.2
    (X.lift' (D.s.pfst p)).2
  have hU'' := Formalism.MainNotions.LatticeGluingRadicals.a_HU (X.abelian₂ (D.s.pfst p)) hF.1 (X.fl (D.s.pfst p)) (X.fl' (D.s.psnd p)) hF.2.2.1.2
    (X.lift' (D.s.psnd p)).2
  have hN' := Formalism.MainNotions.LatticeGluingRadicals.a_HNd (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) (hne _ hG1)
  have hN'' : Formalism.MainNotions.LatticeGluingRadicals.HNd (X.fl (D.s.pfst p)) (X.fl' (D.s.psnd p)) := by
    rw [X.pfl p]
    exact Formalism.MainNotions.LatticeGluingRadicals.a_HNd _ _ (hne _ hG2)
  refine ⟨(X.beta p).symm, Formalism.MainNotions.LatticeGluingRadicals.k_pair_symm hP, ?_⟩
  have h0 := X.s0_eq p
  rw [hs] at h0
  unfold Lat.s0 at h0 ⊢
  rw [Formalism.MainNotions.LatticeGluingRadicals.k_Th_swap hP, Formalism.MainNotions.LatticeGluingRadicals.c_finrank_Th'' hU' hN', ← Formalism.MainNotions.LatticeGluingRadicals.c_finrank_Th hU'' hN'']
  exact h0.symm
end Formalism.MainNotions.BridgeLemma₂
