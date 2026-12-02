-- Prove2me | solution 1 for Formalism.L2.DIV.nb_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:14.283987+00:00
-- url     : https://prove2.me/submissions/93329e92-2c47-40b2-ac45-61b38357a51a

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_b4.hex_9c.Thm_Formalism_L2_DIV_nb_mem_nabW
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul
import Theorems.hex_46.hex_5f.Thm_Formalism_L2_DIV_nb_scaleW
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3c.hex_29.Thm_Formalism_L2_DIV_mem_localized_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight n) (d : 𝓞 K) (g : ι → GL (Fin n) K)
    (h1 : ∀ τ a b, algebraMap (𝓞 K) K d * (g τ : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K))
    (h2 : ∀ τ a b, algebraMap (𝓞 K) K d * (((g τ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K))
    (x : Pol K ι n) (hx : x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam)) :
    d ^ nbN lam • actP lam g x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam) := by
  rw [← nb_mem_nabW] at hx ⊢
  rw [nb_osmul, map_pow]
  exact nb_scaleW w lam _ g (fun τ a b => (mem_localized_one_iff w _).1 (h1 τ a b))
    (fun τ a b => (mem_localized_one_iff w _).1 (h2 τ a b)) x hx
end Formalism.L2.DIV
