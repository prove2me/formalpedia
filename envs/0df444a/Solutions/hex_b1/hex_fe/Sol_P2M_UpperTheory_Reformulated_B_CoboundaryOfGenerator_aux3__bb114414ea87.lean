-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_CoboundaryOfGenerator_aux3__bb114414ea87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T19:59:05.485707+00:00
-- url     : https://prove2.me/submissions/25bb50d1-efbf-4f9b-ac89-3f77b5007547

import Mathlib
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux3
theorem _root_.solution.{u_1, u_2, u_3} :
    ∀ {R : Type u_3} [inst : CommRing R] {G : Type u_1} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_2}
      [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      [inst_5 : TopologicalSpace M]
      (rho :
        @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4),
      And
        (@Continuous G M inst_2 inst_5
          (@OfNat.ofNat (G → M) (nat_lit 0)
            (@Zero.toOfNat0 (G → M)
              (@AddZero.toZero (G → M)
                (@AddZeroClass.toAddZero (G → M)
                  (@AddMonoid.toAddZeroClass (G → M)
                    (@AddCommMonoid.toAddMonoid (G → M)
                      (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))))
        (∀ (g h : G),
          @Eq M
            (@OfNat.ofNat (G → M) (nat_lit 0)
              (@Zero.toOfNat0 (G → M)
                (@AddZero.toZero (G → M)
                  (@AddZeroClass.toAddZero (G → M)
                    (@AddMonoid.toAddZeroClass (G → M)
                      (@AddCommMonoid.toAddMonoid (G → M)
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))
              (@HMul.hMul G G G
                (@instHMul G
                  (@MulOne.toMul G
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                g h))
            (@HAdd.hAdd M M M
              (@instHAdd M
                (@AddCommMagma.toAdd M
                  (@AddCommSemigroup.toAddCommMagma M
                    (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
              (@OfNat.ofNat (G → M) (nat_lit 0)
                (@Zero.toOfNat0 (G → M)
                  (@AddZero.toZero (G → M)
                    (@AddZeroClass.toAddZero (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))
                g)
              (@DFunLike.coe
                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                M (fun (x : M) ↦ M)
                (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_3)
                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                (@DFunLike.coe
                  (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3)
                    inst_4)
                  G
                  (fun (x : G) ↦
                    @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  (@MonoidHom.instFunLike G
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                    (@MulOneClass.toMulOne
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (@MulZeroOneClass.toMulOneClass
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@instMulZeroOneClassOfSemiring
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                  rho g)
                (@OfNat.ofNat (G → M) (nat_lit 0)
                  (@Zero.toOfNat0 (G → M)
                    (@AddZero.toZero (G → M)
                      (@AddZeroClass.toAddZero (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                              @AddCommGroup.toAddCommMonoid M inst_3))))))
                  h)))) := by
  intro R _ G _ _ M _ _ _ rho
  exact ⟨continuous_const, fun g h => by simp⟩
end UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux3
