-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.evC_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:16:04.110553+00:00
-- url     : https://prove2.me/submissions/97362d31-0dc5-4b8a-b46f-c93a22c5aaed

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Theorems.hex_ed.hex_d8.Thm_Formalism_L2_G_RelativeIndexFlags_Core_fnOf_ten
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_9a.hex_3a.Thm_Formalism_L2_G_Cmp_evC_prod
import Theorems.hex_e4.hex_4d.Thm_Formalism_L2_G_RelativeIndexFlags_Core_map_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {LL : Type} [Field LL]
  (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (lam : Tau → DomWeight (P.m + 1))
  (M N : Tau → GL (Fin (P.m + 1)) LL) (embLL : LL →+* ℂ)
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution (G : Tau → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ)
    (f : ∀ v, Fin (P.n' v) → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) ℤ)
    (ft : Tau → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) ℤ)
    (hid : ∀ x : Σ v : Fin P.nV, Fin (P.n' v), BlockRealisation P pos lam M N embLL x (f x.1 x.2) (ft (pos x))) (z : Frames G) :
    evC P rfl pos G (mcOf M embLL) (map embLL (gen P rfl pos N f)) z =
      fnOf G (shiftOf lam) (kcOf M N embLL) (ten fun τ => map (Int.castRingHom ℂ) (ft τ)) z := by
  rw [map_gen, evC_prod, fnOf_ten, ← pos.prod_comp, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun s _ => hid ⟨v, s⟩ z.1 z.2
end Formalism.L2.G.RelativeIndexFlags.Core
