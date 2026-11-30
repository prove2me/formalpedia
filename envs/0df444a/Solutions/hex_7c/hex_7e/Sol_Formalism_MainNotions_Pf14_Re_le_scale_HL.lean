-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.Re_le_scale_HL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:18:11.78605+00:00
-- url     : https://prove2.me/submissions/2d1a9f59-fb1e-4ec0-b374-9bcb05f3ee53

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_cc.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeAdaptedBasis
import Theorems.hex_2b.hex_f2.Thm_Formalism_MainNotions_Pf14_edge_lattice_adapted_basis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c1.Thm_Formalism_L2_G_Model_scale_span
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (m r : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hd : IsDominant lam0) (e : Edge W Qq (m + 1)) (he : IsEdge p n' r e) (M : ℕ) (hM : ordMax r lam0 ≤ M) :
    Re p ι σ w r lam0 e ≤ scale (algebraMap O Kf w ^ (-(M : ℤ))) (HL (O := O) ι σ lam0 e.src) := by
  obtain ⟨I, hI, x, π, hsrc, -, -, -, hmax, hRe, -⟩ := edge_lattice_adapted_basis h m r lam0 hd e he
  have hw := w_ne h
  rw [← hRe, ← hsrc, scale_span, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hk : 0 ≤ (M : ℤ) - order r lam0 (π i) := by linarith [hmax i]
  obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le hk
  have he' : (algebraMap O Kf w ^ (-order r lam0 (π i))) • x i =
      (w ^ k) • ((algebraMap O Kf w ^ (-(M : ℤ))) • x i) := by
    rw [← algebraMap_smul Kf (w ^ k), smul_smul, map_pow, ← zpow_natCast, ← zpow_add₀ hw]
    congr 2
    omega
  beta_reduce
  rw [SetLike.mem_coe, he']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.MainNotions.Pf14
