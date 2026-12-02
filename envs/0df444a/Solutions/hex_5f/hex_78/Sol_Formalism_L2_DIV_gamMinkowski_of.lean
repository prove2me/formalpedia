-- Prove2me | solution 1 for Formalism.L2.DIV.gamMinkowski_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:41:23.462188+00:00
-- url     : https://prove2.me/submissions/a9ad89d9-dea0-4d56-9538-75110d69ff46

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_38.hex_a2.Thm_Formalism_L2_DIV_level_subgroup_finite_index
import Theorems.hex_15.hex_ab.Thm_Formalism_L2_DIV_stabilizers_finite
import Theorems.hex_11.hex_97.Thm_Formalism_L2_DIV_gamma_stabilizes_lattice
import Theorems.hex_3e.hex_c3.Thm_Formalism_L2_DIV_lattice_unimodular_at
import Theorems.hex_28.hex_53.Thm_Formalism_L2_DIV_mk_card_dvd
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution (hM : Formalism.HermitianLatticeCounting.S6.MinkowskiBound) : GamMinkowski := by
  intro F E _ _ _ _ _ _ hc LL _ n J L β D hU hβ c
  have hle : lev hc J β D ≤ stabGL (hatL (F := F) L) := fun x hx =>
    ((level_subgroup_finite_index F E hc LL n J L β D hβ).1 hx).2
  have hst := gamma_stabilizes_lattice F E hc n J L (lev hc J β D) hle c
  have hlat := (lattice_unimodular_at F E hc n J L (lev hc J β D) hU c).lat
  have hfin := stabilizers_finite F E hc LL n J L β D hU hβ c
  have hinj : Function.Injective ((UR hc J).subtype.comp (Gam c).subtype) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hcard : Nat.card (Gam c) = Nat.card ((Gam c).map (UR hc J).subtype) :=
    Nat.card_congr ((Gam c).equivMapOfInjective _ Subtype.val_injective).toEquiv
  have hfin' : Finite ((Gam c).map (UR hc J).subtype) :=
    Finite.of_equiv _ ((Gam c).equivMapOfInjective _ Subtype.val_injective).toEquiv
  rw [hcard]
  refine mk_card_dvd hM (latAt L c) hlat _ hfin' ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hst γ hγ
end Formalism.L2.DIV
