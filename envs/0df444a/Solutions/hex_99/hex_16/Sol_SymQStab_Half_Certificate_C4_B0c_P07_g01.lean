-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:18.06751+00:00
-- url     : https://prove2.me/submissions/51647564-1a3c-4346-a244-4a6981db1a60

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0c_sub_109_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 389730922 424876262) (.lf 389730922 424876262)) (.lf 469524968 519789180)) (.spT (.spC (.lf 379626589 412064385) (.lf 379626589 412064385)) (.lf 457676835 504008392))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_109_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 550154075 617170048) (.lf 586831013 665308529)) (.spT (.lf 535169988 596760535) (.lf 573236472 643783840))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_109_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 372131897 402345598) (.lf 372131897 402345598)) (.lf 449124704 491368530)) (.spT (.lf 366007752 394326290) (.lf 442522304 481884179))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_109_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 523523513 581862516) (.lf 563117728 628055767)) (.spT (.lf 517572444 571648504) (.lf 554387221 614960006))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_109_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 362299008 388517329) (.lf 437647832 474797589)) (.spT (.lf 359476815 384180640) (.lf 433851329 469401437))) (.spC (.spT (.lf 512459977 561446391) (.lf 548911105 606474255)) (.spT (.lf 507909055 555349324) (.lf 545177015 599006077)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_109_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357384146 381412479) (.lf 431325693 465366944)) (.spT (.lf 355288051 379343489) (.lf 429561631 462805553))) (.spC (.spT (.lf 504946502 550373974) (.lf 541997084 593776084)) (.spT (.lf 503470050 547858538) (.lf 540412297 590078249)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_109 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 389730922 424876262) (.lf 389730922 424876262)) (.lf 469524968 519789180)) (.spT (.spC (.lf 379626589 412064385) (.lf 379626589 412064385)) (.lf 457676835 504008392))) (.spC (.spT (.lf 550154075 617170048) (.lf 586831013 665308529)) (.spT (.lf 535169988 596760535) (.lf 573236472 643783840)))) (.spT (.spC (.spT (.spC (.lf 372131897 402345598) (.lf 372131897 402345598)) (.lf 449124704 491368530)) (.spT (.lf 366007752 394326290) (.lf 442522304 481884179))) (.spC (.spT (.lf 523523513 581862516) (.lf 563117728 628055767)) (.spT (.lf 517572444 571648504) (.lf 554387221 614960006))))) (.spC (.spT (.spC (.spT (.lf 362299008 388517329) (.lf 437647832 474797589)) (.spT (.lf 359476815 384180640) (.lf 433851329 469401437))) (.spC (.spT (.lf 512459977 561446391) (.lf 548911105 606474255)) (.spT (.lf 507909055 555349324) (.lf 545177015 599006077)))) (.spT (.spC (.spT (.lf 357384146 381412479) (.lf 431325693 465366944)) (.spT (.lf 355288051 379343489) (.lf 429561631 462805553))) (.spC (.spT (.lf 504946502 550373974) (.lf 541997084 593776084)) (.spT (.lf 503470050 547858538) (.lf 540412297 590078249)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0c_sub_109_p0 c4_B0c_sub_109_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0c_sub_109_p2 c4_B0c_sub_109_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B0c_sub_109_p4 c4_B0c_sub_109_p5))

private theorem c4_B0c_sub_110_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 732501066 848147499) (.lf 723917069 833840837)) (.spC (.lf 877115010 1046205727) (.lf 877115010 1046205727))) (.spT (.spC (.lf 705820921 804632524) (.lf 705820921 804632524)) (.spC (.lf 846985105 991333542) (.lf 846985105 991333542)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_110_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 1020190728 1248465774) (.lf 1020190728 1248465774)) (.lf 1155013020 1455476379)) (.spT (.lf 985713459 1181520095) (.lf 1119474158 1374958645))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_110_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 690913235 779175838) (.lf 690913235 779175838)) (.lf 830882727 957860296)) (.spT (.spC (.lf 684218340 765263730) (.lf 684218340 765263730)) (.lf 825780755 940742140))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_110_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 965967879 1140007390) (.lf 1034676891 1232966642)) (.spT (.lf 959396668 1118510538) (.lf 1027638273 1206823202))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_110 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 732501066 848147499) (.lf 723917069 833840837)) (.spC (.lf 877115010 1046205727) (.lf 877115010 1046205727))) (.spT (.spC (.lf 705820921 804632524) (.lf 705820921 804632524)) (.spC (.lf 846985105 991333542) (.lf 846985105 991333542)))) (.spC (.spT (.spC (.lf 1020190728 1248465774) (.lf 1020190728 1248465774)) (.lf 1155013020 1455476379)) (.spT (.lf 985713459 1181520095) (.lf 1119474158 1374958645)))) (.spT (.spC (.spT (.spC (.lf 690913235 779175838) (.lf 690913235 779175838)) (.lf 830882727 957860296)) (.spT (.spC (.lf 684218340 765263730) (.lf 684218340 765263730)) (.lf 825780755 940742140))) (.spC (.spT (.lf 965967879 1140007390) (.lf 1034676891 1232966642)) (.spT (.lf 959396668 1118510538) (.lf 1027638273 1206823202))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0c_sub_110_p0 c4_B0c_sub_110_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0c_sub_110_p2 c4_B0c_sub_110_p3))

private theorem c4_B0c_sub_111_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1289177584 1668727740) (.lf 1355357132 1777262198)) (.spT (.lf 1249673094 1573292006) (.lf 1311132427 1670602616))) (.spC (.spT (.lf 1541745888 2108988740) (.lf 1604418485 2221799415)) (.lf 1558226014 2080142504))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_111_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1286190249 1588385186) (.lf 1283678159 1570800554)) (.spC (.lf 1528037988 1962149874) (.lf 1528037988 1962149874))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_111_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩
      (.spC (.spT (.lf 1779596751 2569123534) (.lf 1890597755 2809028931)) (.lf 1783948651 2500429612)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_111_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 2004846347 3060408121) (.lf 2004846347 3060408121)) (.spC (.lf 2117568632 3326110649) (.lf 2117568632 3326110649))) (.spT (.lf 2001863704 2936033437) (.lf 2052692274 3053330139))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_111_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1749601561 2347680968) (.lf 1749601561 2347680968)) (.spC (.lf 1960134529 2732448116) (.lf 1960134529 2732448116))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_111 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1289177584 1668727740) (.lf 1355357132 1777262198)) (.spT (.lf 1249673094 1573292006) (.lf 1311132427 1670602616))) (.spC (.spT (.lf 1541745888 2108988740) (.lf 1604418485 2221799415)) (.lf 1558226014 2080142504))) (.spT (.spC (.lf 1286190249 1588385186) (.lf 1283678159 1570800554)) (.spC (.lf 1528037988 1962149874) (.lf 1528037988 1962149874)))) (.spC (.spT (.spC (.spT (.lf 1779596751 2569123534) (.lf 1890597755 2809028931)) (.lf 1783948651 2500429612)) (.spC (.spT (.spC (.lf 2004846347 3060408121) (.lf 2004846347 3060408121)) (.spC (.lf 2117568632 3326110649) (.lf 2117568632 3326110649))) (.spT (.lf 2001863704 2936033437) (.lf 2052692274 3053330139)))) (.spT (.spC (.lf 1749601561 2347680968) (.lf 1749601561 2347680968)) (.spC (.lf 1960134529 2732448116) (.lf 1960134529 2732448116))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0c_sub_111_p0 c4_B0c_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩) (by decide +kernel) c4_B0c_sub_111_p2 c4_B0c_sub_111_p3) c4_B0c_sub_111_p4))

theorem c4_B0c_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_113_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15291668 15291668) (.lf 16292042 16762188)) (.spT (.lf 15272400 15272400) (.lf 16276148 16738346))) (.lf 21490565 21490565)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15253205 15253205) (.lf 16255213 16720086)) (.spT (.lf 15234084 15234084) (.lf 16231472 16696345))) (.lf 21451455 21451455)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26457396 26457396) (.lf 28490605 29362321)) (.spT (.lf 26417711 26417711) (.lf 28448891 29320607))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15215036 15215036) (.lf 16216008 16680806)) (.spT (.lf 15196062 15196062) (.lf 16200156 16664955))) (.lf 21412679 21412679)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15177159 15177159) (.lf 16174882 16644442)) (.spT (.lf 15158329 15158329) (.lf 16159117 16620795))) (.lf 21374231 21374231)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26378390 26378390) (.lf 28421123 29280837)) (.spT (.lf 26339428 26339428) (.lf 28393395 29239245))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15139571 15139571) (.lf 16151088 16605603)) (.spT (.lf 15120883 15120883) (.lf 16119635 16582014))) (.lf 21336109 21336109)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15102267 15102267) (.lf 16103970 16566505)) (.spT (.lf 15083721 15083721) (.lf 16088274 16542961))) (.lf 21298309 21298309)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26300823 26300823) (.lf 28346459 29197142)) (.spT (.lf 26262569 26262569) (.lf 28304875 29141696))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15065246 15065246) (.lf 16072478 16524093)) (.spT (.lf 15046840 15046840) (.lf 16056798 16508412))) (.lf 21260828 21260828)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15028503 15028503) (.lf 16033392 16485240)) (.spT (.lf 15010235 15010235) (.lf 16017757 16469605))) (.lf 21223661 21223661)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_113_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26224663 26224663) (.lf 28277355 29110698)) (.spT (.lf 26187101 26187101) (.lf 28222071 29083056))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_113 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15291668 15291668) (.lf 16292042 16762188)) (.spT (.lf 15272400 15272400) (.lf 16276148 16738346))) (.lf 21490565 21490565)) (.spT (.spC (.spT (.lf 15253205 15253205) (.lf 16255213 16720086)) (.spT (.lf 15234084 15234084) (.lf 16231472 16696345))) (.lf 21451455 21451455))) (.spC (.spT (.lf 26457396 26457396) (.lf 28490605 29362321)) (.spT (.lf 26417711 26417711) (.lf 28448891 29320607)))) (.spT (.spC (.spT (.spC (.spT (.lf 15215036 15215036) (.lf 16216008 16680806)) (.spT (.lf 15196062 15196062) (.lf 16200156 16664955))) (.lf 21412679 21412679)) (.spT (.spC (.spT (.lf 15177159 15177159) (.lf 16174882 16644442)) (.spT (.lf 15158329 15158329) (.lf 16159117 16620795))) (.lf 21374231 21374231))) (.spC (.spT (.lf 26378390 26378390) (.lf 28421123 29280837)) (.spT (.lf 26339428 26339428) (.lf 28393395 29239245))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15139571 15139571) (.lf 16151088 16605603)) (.spT (.lf 15120883 15120883) (.lf 16119635 16582014))) (.lf 21336109 21336109)) (.spT (.spC (.spT (.lf 15102267 15102267) (.lf 16103970 16566505)) (.spT (.lf 15083721 15083721) (.lf 16088274 16542961))) (.lf 21298309 21298309))) (.spC (.spT (.lf 26300823 26300823) (.lf 28346459 29197142)) (.spT (.lf 26262569 26262569) (.lf 28304875 29141696)))) (.spT (.spC (.spT (.spC (.spT (.lf 15065246 15065246) (.lf 16072478 16524093)) (.spT (.lf 15046840 15046840) (.lf 16056798 16508412))) (.lf 21260828 21260828)) (.spT (.spC (.spT (.lf 15028503 15028503) (.lf 16033392 16485240)) (.spT (.lf 15010235 15010235) (.lf 16017757 16469605))) (.lf 21223661 21223661))) (.spC (.spT (.lf 26224663 26224663) (.lf 28277355 29110698)) (.spT (.lf 26187101 26187101) (.lf 28222071 29083056)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩) (by decide +kernel) c4_B0c_sub_113_p0 c4_B0c_sub_113_p1) c4_B0c_sub_113_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩) (by decide +kernel) c4_B0c_sub_113_p3 c4_B0c_sub_113_p4) c4_B0c_sub_113_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩) (by decide +kernel) c4_B0c_sub_113_p6 c4_B0c_sub_113_p7) c4_B0c_sub_113_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩) (by decide +kernel) c4_B0c_sub_113_p9 c4_B0c_sub_113_p10) c4_B0c_sub_113_p11)))

private theorem c4_B0c_sub_114_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14992036 14992036) (.lf 16001979 16454395)) (.spT (.lf 14973906 14973906) (.lf 15978561 16430978))) (.lf 21186806 21186806)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14955843 14955843) (.lf 15963026 16413229)) (.spT (.lf 14937847 14937847) (.lf 15947444 16397647))) (.lf 21150259 21150259)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26149881 26149881) (.lf 28208280 29041044)) (.spT (.lf 26112997 26112997) (.lf 28153186 28985949))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14919919 14919919) (.lf 15931878 16380216)) (.spT (.lf 14902057 14902057) (.lf 15908552 16356890))) (.lf 21114017 21114017)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14884262 14884262) (.lf 15893047 16340300)) (.spT (.lf 14866533 14866533) (.lf 15885283 16324772))) (.lf 21078076 21078076)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26076446 26076446) (.lf 28125773 28962925)) (.spT (.lf 26040225 26040225) (.lf 28098293 28921705))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14848870 14848870) (.lf 15862020 16304587)) (.spT (.lf 14831272 14831272) (.lf 15846530 16281351))) (.lf 21042434 21042434)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14813739 14813739) (.lf 15823340 16266061)) (.spT (.lf 14796271 14796271) (.lf 15815610 16250601))) (.lf 21007087 21007087)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26004331 26004331) (.lf 28057173 28891403)) (.spT (.lf 25968759 25968759) (.lf 28016094 28850324))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14778867 14778867) (.lf 15792465 16234549)) (.spT (.lf 14761527 14761527) (.lf 15777028 16211393))) (.lf 20972032 20972032)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14744250 14744250) (.lf 15761636 16203858)) (.spT (.lf 14727037 14727037) (.lf 15746228 16173044))) (.lf 20937266 20937266)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_114_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25933507 25933507) (.lf 27988748 28808835)) (.spT (.lf 25898571 25898571) (.lf 27961442 28781529))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_114 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14992036 14992036) (.lf 16001979 16454395)) (.spT (.lf 14973906 14973906) (.lf 15978561 16430978))) (.lf 21186806 21186806)) (.spT (.spC (.spT (.lf 14955843 14955843) (.lf 15963026 16413229)) (.spT (.lf 14937847 14937847) (.lf 15947444 16397647))) (.lf 21150259 21150259))) (.spC (.spT (.lf 26149881 26149881) (.lf 28208280 29041044)) (.spT (.lf 26112997 26112997) (.lf 28153186 28985949)))) (.spT (.spC (.spT (.spC (.spT (.lf 14919919 14919919) (.lf 15931878 16380216)) (.spT (.lf 14902057 14902057) (.lf 15908552 16356890))) (.lf 21114017 21114017)) (.spT (.spC (.spT (.lf 14884262 14884262) (.lf 15893047 16340300)) (.spT (.lf 14866533 14866533) (.lf 15885283 16324772))) (.lf 21078076 21078076))) (.spC (.spT (.lf 26076446 26076446) (.lf 28125773 28962925)) (.spT (.lf 26040225 26040225) (.lf 28098293 28921705))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14848870 14848870) (.lf 15862020 16304587)) (.spT (.lf 14831272 14831272) (.lf 15846530 16281351))) (.lf 21042434 21042434)) (.spT (.spC (.spT (.lf 14813739 14813739) (.lf 15823340 16266061)) (.spT (.lf 14796271 14796271) (.lf 15815610 16250601))) (.lf 21007087 21007087))) (.spC (.spT (.lf 26004331 26004331) (.lf 28057173 28891403)) (.spT (.lf 25968759 25968759) (.lf 28016094 28850324)))) (.spT (.spC (.spT (.spC (.spT (.lf 14778867 14778867) (.lf 15792465 16234549)) (.spT (.lf 14761527 14761527) (.lf 15777028 16211393))) (.lf 20972032 20972032)) (.spT (.spC (.spT (.lf 14744250 14744250) (.lf 15761636 16203858)) (.spT (.lf 14727037 14727037) (.lf 15746228 16173044))) (.lf 20937266 20937266))) (.spC (.spT (.lf 25933507 25933507) (.lf 27988748 28808835)) (.spT (.lf 25898571 25898571) (.lf 27961442 28781529)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩) (by decide +kernel) c4_B0c_sub_114_p0 c4_B0c_sub_114_p1) c4_B0c_sub_114_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩) (by decide +kernel) c4_B0c_sub_114_p3 c4_B0c_sub_114_p4) c4_B0c_sub_114_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩) (by decide +kernel) c4_B0c_sub_114_p6 c4_B0c_sub_114_p7) c4_B0c_sub_114_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩) (by decide +kernel) c4_B0c_sub_114_p9 c4_B0c_sub_114_p10) c4_B0c_sub_114_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 389730922 424876262) (.lf 389730922 424876262)) (.lf 469524968 519789180)) (.spT (.spC (.lf 379626589 412064385) (.lf 379626589 412064385)) (.lf 457676835 504008392))) (.spC (.spT (.lf 550154075 617170048) (.lf 586831013 665308529)) (.spT (.lf 535169988 596760535) (.lf 573236472 643783840)))) (.spT (.spC (.spT (.spC (.lf 372131897 402345598) (.lf 372131897 402345598)) (.lf 449124704 491368530)) (.spT (.lf 366007752 394326290) (.lf 442522304 481884179))) (.spC (.spT (.lf 523523513 581862516) (.lf 563117728 628055767)) (.spT (.lf 517572444 571648504) (.lf 554387221 614960006))))) (.spC (.spT (.spC (.spT (.lf 362299008 388517329) (.lf 437647832 474797589)) (.spT (.lf 359476815 384180640) (.lf 433851329 469401437))) (.spC (.spT (.lf 512459977 561446391) (.lf 548911105 606474255)) (.spT (.lf 507909055 555349324) (.lf 545177015 599006077)))) (.spT (.spC (.spT (.lf 357384146 381412479) (.lf 431325693 465366944)) (.spT (.lf 355288051 379343489) (.lf 429561631 462805553))) (.spC (.spT (.lf 504946502 550373974) (.lf 541997084 593776084)) (.spT (.lf 503470050 547858538) (.lf 540412297 590078249)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 732501066 848147499) (.lf 723917069 833840837)) (.spC (.lf 877115010 1046205727) (.lf 877115010 1046205727))) (.spT (.spC (.lf 705820921 804632524) (.lf 705820921 804632524)) (.spC (.lf 846985105 991333542) (.lf 846985105 991333542)))) (.spC (.spT (.spC (.lf 1020190728 1248465774) (.lf 1020190728 1248465774)) (.lf 1155013020 1455476379)) (.spT (.lf 985713459 1181520095) (.lf 1119474158 1374958645)))) (.spT (.spC (.spT (.spC (.lf 690913235 779175838) (.lf 690913235 779175838)) (.lf 830882727 957860296)) (.spT (.spC (.lf 684218340 765263730) (.lf 684218340 765263730)) (.lf 825780755 940742140))) (.spC (.spT (.lf 965967879 1140007390) (.lf 1034676891 1232966642)) (.spT (.lf 959396668 1118510538) (.lf 1027638273 1206823202))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1289177584 1668727740) (.lf 1355357132 1777262198)) (.spT (.lf 1249673094 1573292006) (.lf 1311132427 1670602616))) (.spC (.spT (.lf 1541745888 2108988740) (.lf 1604418485 2221799415)) (.lf 1558226014 2080142504))) (.spT (.spC (.lf 1286190249 1588385186) (.lf 1283678159 1570800554)) (.spC (.lf 1528037988 1962149874) (.lf 1528037988 1962149874)))) (.spC (.spT (.spC (.spT (.lf 1779596751 2569123534) (.lf 1890597755 2809028931)) (.lf 1783948651 2500429612)) (.spC (.spT (.spC (.lf 2004846347 3060408121) (.lf 2004846347 3060408121)) (.spC (.lf 2117568632 3326110649) (.lf 2117568632 3326110649))) (.spT (.lf 2001863704 2936033437) (.lf 2052692274 3053330139)))) (.spT (.spC (.lf 1749601561 2347680968) (.lf 1749601561 2347680968)) (.spC (.lf 1960134529 2732448116) (.lf 1960134529 2732448116))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15291668 15291668) (.lf 16292042 16762188)) (.spT (.lf 15272400 15272400) (.lf 16276148 16738346))) (.lf 21490565 21490565)) (.spT (.spC (.spT (.lf 15253205 15253205) (.lf 16255213 16720086)) (.spT (.lf 15234084 15234084) (.lf 16231472 16696345))) (.lf 21451455 21451455))) (.spC (.spT (.lf 26457396 26457396) (.lf 28490605 29362321)) (.spT (.lf 26417711 26417711) (.lf 28448891 29320607)))) (.spT (.spC (.spT (.spC (.spT (.lf 15215036 15215036) (.lf 16216008 16680806)) (.spT (.lf 15196062 15196062) (.lf 16200156 16664955))) (.lf 21412679 21412679)) (.spT (.spC (.spT (.lf 15177159 15177159) (.lf 16174882 16644442)) (.spT (.lf 15158329 15158329) (.lf 16159117 16620795))) (.lf 21374231 21374231))) (.spC (.spT (.lf 26378390 26378390) (.lf 28421123 29280837)) (.spT (.lf 26339428 26339428) (.lf 28393395 29239245))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15139571 15139571) (.lf 16151088 16605603)) (.spT (.lf 15120883 15120883) (.lf 16119635 16582014))) (.lf 21336109 21336109)) (.spT (.spC (.spT (.lf 15102267 15102267) (.lf 16103970 16566505)) (.spT (.lf 15083721 15083721) (.lf 16088274 16542961))) (.lf 21298309 21298309))) (.spC (.spT (.lf 26300823 26300823) (.lf 28346459 29197142)) (.spT (.lf 26262569 26262569) (.lf 28304875 29141696)))) (.spT (.spC (.spT (.spC (.spT (.lf 15065246 15065246) (.lf 16072478 16524093)) (.spT (.lf 15046840 15046840) (.lf 16056798 16508412))) (.lf 21260828 21260828)) (.spT (.spC (.spT (.lf 15028503 15028503) (.lf 16033392 16485240)) (.spT (.lf 15010235 15010235) (.lf 16017757 16469605))) (.lf 21223661 21223661))) (.spC (.spT (.lf 26224663 26224663) (.lf 28277355 29110698)) (.spT (.lf 26187101 26187101) (.lf 28222071 29083056)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14992036 14992036) (.lf 16001979 16454395)) (.spT (.lf 14973906 14973906) (.lf 15978561 16430978))) (.lf 21186806 21186806)) (.spT (.spC (.spT (.lf 14955843 14955843) (.lf 15963026 16413229)) (.spT (.lf 14937847 14937847) (.lf 15947444 16397647))) (.lf 21150259 21150259))) (.spC (.spT (.lf 26149881 26149881) (.lf 28208280 29041044)) (.spT (.lf 26112997 26112997) (.lf 28153186 28985949)))) (.spT (.spC (.spT (.spC (.spT (.lf 14919919 14919919) (.lf 15931878 16380216)) (.spT (.lf 14902057 14902057) (.lf 15908552 16356890))) (.lf 21114017 21114017)) (.spT (.spC (.spT (.lf 14884262 14884262) (.lf 15893047 16340300)) (.spT (.lf 14866533 14866533) (.lf 15885283 16324772))) (.lf 21078076 21078076))) (.spC (.spT (.lf 26076446 26076446) (.lf 28125773 28962925)) (.spT (.lf 26040225 26040225) (.lf 28098293 28921705))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14848870 14848870) (.lf 15862020 16304587)) (.spT (.lf 14831272 14831272) (.lf 15846530 16281351))) (.lf 21042434 21042434)) (.spT (.spC (.spT (.lf 14813739 14813739) (.lf 15823340 16266061)) (.spT (.lf 14796271 14796271) (.lf 15815610 16250601))) (.lf 21007087 21007087))) (.spC (.spT (.lf 26004331 26004331) (.lf 28057173 28891403)) (.spT (.lf 25968759 25968759) (.lf 28016094 28850324)))) (.spT (.spC (.spT (.spC (.spT (.lf 14778867 14778867) (.lf 15792465 16234549)) (.spT (.lf 14761527 14761527) (.lf 15777028 16211393))) (.lf 20972032 20972032)) (.spT (.spC (.spT (.lf 14744250 14744250) (.lf 15761636 16203858)) (.spT (.lf 14727037 14727037) (.lf 15746228 16173044))) (.lf 20937266 20937266))) (.spC (.spT (.lf 25933507 25933507) (.lf 27988748 28808835)) (.spT (.lf 25898571 25898571) (.lf 27961442 28781529)))))) = true) :=
  ⟨c4_B0c_sub_109, c4_B0c_sub_110, c4_B0c_sub_111, c4_B0c_bot_s1_1, c4_B0c_sub_113, c4_B0c_sub_114⟩
