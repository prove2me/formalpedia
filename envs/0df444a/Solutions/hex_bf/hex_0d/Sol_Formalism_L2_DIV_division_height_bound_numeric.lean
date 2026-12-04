-- Prove2me | solution 1 for Formalism.L2.DIV.division_height_bound_numeric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:15:56.678882+00:00
-- url     : https://prove2.me/submissions/6853813f-1ae4-452d-b6b7-5c9a5214bf6a

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Theorems.hex_55.hex_5c.Thm_Formalism_L2_DIV_RecNums_ofNum_hu
import Theorems.hex_c8.hex_8a.Thm_Formalism_L2_DIV_RecNums_ofNum_rhs
import Theorems.hex_d6.hex_d8.Thm_Formalism_L2_DIV_FoOf_num
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_75.hex_16.Thm_Formalism_L2_DIV_division_height_bound_clauses
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open NumberField IsDedekindDomain Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution [IsTotallyComplex K] (A : FamIn K G Pl0 T m) {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep)
    (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
    (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
    (Zsc : DefSub A.fam.amb → IndefScale A.fam.base) (C CH : ℝ)
    (Pk : IndefPkg A.fam.amb (faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) C CH)
    (Nd : NumDatum) (eJ : A.fam.base.J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ) (Nc lam0 C0 ce Ch Sw C1 : ℝ)
    (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1) (u : (Dc Pk.Zs).Mem)
    (Nu : Submodule (𝓞 K) (Fin ((Dc Pk.Zs).a u) → K)) (sg : HeightOneSpectrum (𝓞 K) → ℝ)
    (I : DivInputs Pk.core (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H) u Nu sg) :
    DivClauses Pk.core (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H) u Nu sg ∧
      (∃ cu : InfinitePlace K → ℝ, (∀ v, 0 < cu v ∧
          Formalism.HN.opNormAt (Pi.basisFun K (Fin ((Dc Pk.Zs).a u))) ((Dc Pk.Zs).Xc u) (Pi.basisFun K (Fin Pk.core.cols.D)).dualBasis
            (Formalism.HN.dualFrame Pk.core.cols.XE) v (Pk.core.cols.col.B u) ^ 2 ≤ cu v) ∧
        (1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, Real.log (cu v) = Nd.hU Ch δ Tl - meanLog Pk.core.cols.κ) ∧
      Pk.core.cols.muCC - meanLog Pk.core.cols.κ + Nd.hU Ch δ Tl - 2 * FoOf Pk.core ≤
        Nd.mainT Tl + ((50 * C0 + 10) * ((Nd.TT.card : ℝ) * Nd.sc.a * Nd.La) +
          60 * ce * ((Nd.R.m : ℝ) * (Nd.sc.x ^ Nd.sc.eps * (Nd.B0 + Nc)))) ∧
      ((∀ y j, (Zsc Pk.Zs).F0 y j = Nd.Fj ((eJ j).1 + 1) y) →
        Pk.core.cols.muCC - meanLog Pk.core.cols.κ + Nd.hU Ch δ Tl -
            2 * (∑ j, ∑ y ∈ Pk.core.base.Tw, lw y * ((ramw y : ℝ) * Nd.Fj ((eJ j).1 + 1) y)) ≤
          Nd.mainT Tl + ((50 * C0 + 10) * ((Nd.TT.card : ℝ) * Nd.sc.a * Nd.La) +
            60 * ce * ((Nd.R.m : ℝ) * (Nd.sc.x ^ Nd.sc.eps * (Nd.B0 + Nc))))) := by
  have hL := division_height_bound_clauses A hOk hsep P0 ψ0 P1 ψ1 Dc Sp Zsc C CH Pk (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H) u Nu sg I
  have hu := RecNums.ofNum_hu Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H
  have hr := RecNums.ofNum_rhs Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H
  have h2 := hL.2.1
  have h3 := hL.2.2.1
  rw [hu] at h2
  rw [hu, hr] at h3
  refine ⟨hL, h2, h3, fun hF => ?_⟩
  rw [← FoOf_num Pk.core Nd eJ hF]
  exact h3
end Formalism.L2.DIV
