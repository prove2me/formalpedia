-- Prove2me | solution 1 for CerednikDrinfeld.SpecialFormal.Rigidified.IsPeriodValue.isQuadrupleOf
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:06.141142+00:00
-- url     : https://prove2.me/submissions/d41c9803-711e-5b53-88d2-a52ddd5fb3c6

import Mathlib
import Definitions.hex_60.hex_9b.Def_MvFormalGroup_NegV2
import Definitions.hex_0e.hex_e0.Def_CerednikDrinfeld_SpecialFormalModule
import Definitions.hex_6f.hex_41.Def_CerednikDrinfeld_FormalUpperHalfPlaneDatum
import Definitions.hex_44.hex_dc.Def_CerednikDrinfeld_DrinfeldQuadruple
import Definitions.hex_fa.hex_ed.Def_CerednikDrinfeld_GradedCartierModuleData
import Definitions.hex_cb.hex_cd.Def_CerednikDrinfeld_GradedCartierNModule
import Definitions.hex_df.hex_d0.Def_CerednikDrinfeld_CartierModuleModel
import Definitions.hex_97.hex_2f.Def_CerednikDrinfeld_CartierQuadruple
import Definitions.hex_67.hex_06.Def_CerednikDrinfeld_PeriodMapSpec
import Definitions.hex_eb.hex_ff.Def_CerednikDrinfeld_PeriodMap
import Theorems.hex_66.hex_83.Thm_CerednikDrinfeld_SpecialFormal_Rigidified_IsCartierQuadruple_isIsomorphic
import Theorems.hex_bc.hex_02.Thm_CerednikDrinfeld_FormalOmega_DrinfeldDatum_IsQuadrupleOf_of_isIsomorphic
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_CerednikDrinfeld_SpecialFormal_Rigidified_IsPeriodValue_isQuadrupleOf

set_option autoImplicit false

open CerednikDrinfeld CerednikDrinfeld.SpecialFormal CerednikDrinfeld.FormalOmega

open scoped PadicInt Padic

theorem solution
(p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
(ι : Zp2 p →+* WittVector p k)
(Φ : FormalODModule p (WittVector p k ⧸ pIdeal p (WittVector p k)))
(hΦ : Φ.IsSpecial ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι))
(hΦ4 : Φ.HasHeight 4)
    (h0 : ∀ m ∈ Φ.lieZero ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι), Φ.lieVarpi m = 0)
(hcΦ : IsCompl (Φ.gradedPiece ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) 0) (Φ.gradedPiece ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) 1))
(rΦ : (Fin 2 → ℤ_[p]) →+ (Φ.toGradedCartierModuleData ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) hcΦ).NMod)
(hrΦ : ∀ (L : (Φ.toGradedCartierModuleData ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) hcΦ).M →+ (Φ.toGradedCartierModuleData ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) hcΦ).NMod)
  (hL : (Φ.toGradedCartierModuleData ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) hcΦ).IsCanonicalLMap L),
  Set.BijOn rΦ Set.univ ((Φ.toGradedCartierModuleData ((Ideal.Quotient.mk (pIdeal p (WittVector p k))).comp ι) hcΦ).etaPiece L hL.isCartierLMap.map_verschiebung 0 : Set _))
    {B : Type} [CommRing B] [IsNoetherianRing B] [Algebra ℤ_[p] B] (ψ : WittVector p k →+* B) (hB : IsNilpotent (p : B))
    (t : Rigidified p Φ B) (ht : t.IsAdmissible ι ψ)
    (d : OmegaObj (K := ℚ_[p]) (p : ℤ_[p]) B) (hd : t.IsPeriodValue ι hcΦ rΦ ψ d)
    (Q : DrinfeldDatum (K := ℚ_[p]) (p : ℤ_[p]) B) (hQ : t.IsCartierQuadruple ι hcΦ rΦ ψ Q) :
    Q.IsQuadrupleOf d := by
  obtain ⟨Q₀, hQ₀, hQ₀d⟩ := hd
  have hiso : Q₀.IsIsomorphic Q :=
    CerednikDrinfeld.SpecialFormal.Rigidified.IsCartierQuadruple.isIsomorphic p ι Φ hΦ hΦ4 hcΦ rΦ hrΦ ψ hB t ht Q₀ Q hQ₀ hQ
  exact CerednikDrinfeld.FormalOmega.DrinfeldDatum.IsQuadrupleOf.of_isIsomorphic hQ₀d hiso

end S_CerednikDrinfeld_SpecialFormal_Rigidified_IsPeriodValue_isQuadrupleOf
end P2MW
export P2MW.S_CerednikDrinfeld_SpecialFormal_Rigidified_IsPeriodValue_isQuadrupleOf (solution)
